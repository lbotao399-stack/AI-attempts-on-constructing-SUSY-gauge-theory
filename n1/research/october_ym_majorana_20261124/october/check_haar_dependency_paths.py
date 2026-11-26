"""Check direct proof-object edges from joint existence to four original Haar estimates."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess


ROOT = '''YangMills.jointExistence
YangMills.constructed
YM.Nonperturbative.existence
YM.Nonperturbative.continuum_with_position_tests'''.splitlines()
PREFIX = 'YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.'
RUN = ROOT + ['YM.Independent.constructionRun'] + [PREFIX + name for name in (
    'selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric',
    'selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction',
    'allFactorWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction')]
BUDGET = RUN + ['YM.Next.Rank.exists_budget', 'YM.Next.Rank.integral_budget']
DETERMINANT = RUN + [PREFIX + 'plentifulWithPrediction', PREFIX + 'richFaresWithPrediction',
                     'YM.MergeProof.Accent.warrant'] + ['YM.PhysicalNext.InteractingRank.Soft.' + name for name in
                        ('wheeled', 'v_obtain_purchases', 'coupon', 's_postage', 'denture')] + ['YM.Next.Rank.determinant']
AXIAL = ROOT + '''YM.R2IGoals.fromFunded
YM.PhysicalNext.Repeat.Legato.R2I.Funded.jewel
YM.FullVolume.Final.jewelOf17
YM.FullVolume.field_independent
YM.FullVolume.raw_lost
YM.FullVolume.ceiling
YM.Next.Rank.Axial.elimination'''.splitlines()
CHARGED = AXIAL + ['YM.Next.Rank.Axial.charged_integral']
DIRECT_PATHS = [BUDGET, DETERMINANT, AXIAL, CHARGED]
NESTED = ['YM.Next.Rank.determinant', 'YM.Next.Rank.numerator', *CHARGED[-2:]]


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('project', 'reader', 'output'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    table = args.project / 'verification/declaration-usage.tsv'
    table_hash = file_hash(table)
    if table_hash != '1f16d6cbf7cd650c7edccd08f95967ce92cd7e36ec68cfdd081621aec126c5e9':
        raise ValueError('Unexpected October declaration-usage table')
    objects = args.project / '.lake/build/lib/lean'
    with table.open() as f:
        owners = {r['declaration']:r for r in csv.DictReader(f, delimiter='\t')}
    expected = {}
    for path in [*DIRECT_PATHS, NESTED]:
        for parent, child in zip(path, path[1:]):
            expected.setdefault(parent, set()).add(child)
    modules = {}
    checked = {}
    for parent, children in expected.items():
        row = owners[parent]
        module = row['module']
        path = objects/(module.replace('.','/')+'.olean')
        if module not in modules:
            modules[module] = file_hash(path)
        query = module+'\t'+parent+'\n'
        res = subprocess.run([args.reader,objects], input=query, capture_output=True, text=True, check=True)
        lines = res.stdout.splitlines()
        if len(lines) != 1:
            raise ValueError(('missing or repeated declaration', parent))
        name, *refs = lines[0].split('\t')
        if name != parent or children.difference(refs):
            raise ValueError((name, children.difference(refs)))
        checked[parent] = {'module': module, 'line': int(row['source_line']), 'verified_dependencies': sorted(children)}
    result = {'status':'passed', 'submission_commit':'3456e5e75cf8d4cd558955a5c7638fba2d68f464',
              'reader_sha256':file_hash(args.reader), 'usage_table_sha256':table_hash,
              'paths':{p[-1]:p for p in DIRECT_PATHS}, 'within_determinant': NESTED,
              'distinct_direct_edges':sum(map(len,expected.values())), 'module_objects_sha256':modules,
              'checked_parents':checked}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print('Verified', result['distinct_direct_edges'], 'direct edges;', 'path lengths', [len(p)-1 for p in DIRECT_PATHS])


if __name__ == '__main__':
    main()
