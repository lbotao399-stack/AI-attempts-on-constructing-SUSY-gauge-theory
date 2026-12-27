"""Check the pinned manuscripts and compare the independent rank calculations."""
import argparse
import ast
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PIN = 'fd51be19139e4eccc88401304d7f292a406dc87c'


def require(test, where):
    if not test:
        raise ValueError(where)


def inputs():
    seen = set()
    for line in (HERE / 'UPSTREAM.sha256').read_text().splitlines():
        expected, filename = line.split()
        path = ROOT / filename
        require(filename not in seen and path.resolve().is_relative_to(ROOT), filename)
        seen.add(filename)
        if path.is_file() and sha256(path.read_bytes()).hexdigest() == expected:
            continue
        original = subprocess.check_output(['git', 'show', PIN + ':' + filename], cwd=ROOT)
        require(sha256(original).hexdigest() == expected, filename)
    require(len(seen) == 26, 'source inventory')
    print('Verified source contents:', len(seen))


def table(lines, prefix, suffix):
    result = {}
    for line in lines:
        m = re.fullmatch(prefix + r'(\d+) (\d+) (\[.*\])' + suffix, line)
        if m:
            key = int(m[1]), int(m[2])
            require(key not in result, f'duplicate {key}')
            values = ast.literal_eval(m[3])
            require(all(0 <= a and 0 <= b and a+b <= n for n, a, b in values), key)
            result[key] = values
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--records-only', action='store_true',
                        help='Compare archived records without executing the two calculations')
    args = parser.parse_args()
    inputs()
    outputs = []
    for stem in ('verify', 'independent'):
        archived = (HERE / (stem + '.txt')).read_bytes()
        if not args.records_only:
            cmd = [sys.executable, '-I', '-B', '-W', 'error', str(HERE / (stem + '.py'))]
            run = subprocess.run(cmd, check=True, capture_output=True)
            require(not run.stderr and run.stdout == archived, 'mismatch in ' + stem)
        lines = archived.decode().splitlines()
        require(lines[-1] == 'PASS', stem)
        outputs.append(lines)
    first = table(outputs[0], 'N r ', r' H bound \d+')
    second = table(outputs[1], '', '')
    expected = {(6, 1), (6, 2), (6, 3), (8, 4), (10, 4), (10, 5), (10, 6),
                (14, 8), (14, 9), (14, 10)}
    require(set(first) == expected and set(second) == expected | {(18, 12)}, 'row inventory')
    for key, row in first.items():
        require(row == second[key], key)
    require(second[18, 12] == [(0, 0, 0)] * 4, 'extra target')
    require('N=18 r=12 all singlet counts zero' in outputs[0], 'extra count')
    print('Rank rows agree:', len(first), 'and the extra target is empty.')
    print('Recorded outputs only.' if args.records_only else 'Both calculations reproduced.')


if __name__ == '__main__':
    main()
