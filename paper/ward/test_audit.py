"""Small regression tests of report parsing. No Lean installation required."""
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import audit, check_closure


class Reports(unittest.TestCase):
    def test_named_axioms(self):
        output = ("'Paper.t' depends on axioms: [propext,\nQuot.sound, Classical.choice]\n"
                  "'Paper.u' does not depend on any axioms\n")
        names = ['Paper.t', 'Paper.u']
        self.assertEqual(audit(output, names)['Paper.u'], [])
        for change in [output.replace('propext', 'sorryAx'), output.replace('Paper.t', 'Other'),
                       output.split("'Paper.u'")[0], output + output]:
            with self.assertRaises(SystemExit):
                audit(change, names)

    def test_replay_coverage(self):
        output = ('theorem Paper.A Paper.t\nverified Paper.A 1\n'
                  'closed 1 modules 1 declarations\n')
        names = {'Paper.A': ['Paper.t']}
        self.assertEqual(check_closure(output, names)['replayed'], {'Paper.A': 1})
        for change in [output.replace('Paper.t', 'Paper.u'), output.replace('theorem Paper.A', 'theorem B'),
                       output.replace('1 declarations', '2 declarations'), output.split('closed')[0],
                       'skipped Paper.A Paper.secret\n' + output]:
            with self.assertRaises(SystemExit):
                check_closure(change, names)


if __name__ == '__main__':
    unittest.main()
