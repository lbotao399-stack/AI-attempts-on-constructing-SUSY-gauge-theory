"""Verify each direct Lean dependency on the public chronological-trace path."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess


PATH = '''YangMills.jointExistence
YangMills.constructed
YM.Nonperturbative.existence
YM.Nonperturbative.continuum_with_position_tests
YM.Independent.constructionRun
YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric
YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction
YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.allFactorWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction
YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.plentifulWithPrediction
YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.richFaresWithPrediction
YM.MergeProof.Accent.rated
YM.Extraction.crops
YM.Extraction.Difference.completed
_private.YM.Extraction.Equicontinuity.0.YM.Extraction.Difference.comparable
YM.Extraction.Difference.stepTotal
YM.Extraction.Difference.primitive
YM.Slice.Time.organized
YM.Slice.Time.powering
YM.TimeKernel.passage
YM.Holder.finite_lip'''.splitlines()


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('project', 'reader', 'output'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    table = args.project / 'verification/declaration-usage.tsv'
    objects = args.project / '.lake/build/lib/lean'
    with table.open() as f:
        declarations = {r['declaration']: r for r in csv.DictReader(f, delimiter='\t')}
    result = {'submission_commit': '3456e5e75cf8d4cd558955a5c7638fba2d68f464',
              'reader_sha256': digest(args.reader), 'usage_table_sha256': digest(table), 'path': PATH, 'edges': []}
    for parent,child in zip(PATH,PATH[1:]):
        row = declarations[parent]
        mod = row['module']
        input_line = mod + '\t' + parent + '\n'
        process = subprocess.run([args.reader,objects], input=input_line, capture_output=True, text=True, check=True)
        rows = process.stdout.splitlines()
        assert len(rows) == 1, (parent, rows)
        key, *refs = rows[0].split('\t')
        assert key == parent and child in refs, (parent,child)
        result['edges'].append({'parent':parent, 'child':child, 'module':mod,
                                'module_object_sha256':digest(objects/(mod.replace('.', '/')+'.olean')),
                                'parent_source_line':int(row['source_line'])})
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print('Verified', len(result['edges']), 'direct object edges')


if __name__ == '__main__':
    main()
