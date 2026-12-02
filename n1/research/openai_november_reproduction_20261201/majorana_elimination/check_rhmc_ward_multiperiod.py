"""Check four-origin intervals and oriented two-history readings on three tori."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
import lzma
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_rhmc_ward_first_batches import determinant, mean, mean_rows, read_rows


def measurements(run, period, count):
    raw = run['raw'].encode()
    assert sha256(raw).hexdigest() == run['sha256']
    init, *records = [json.loads(line) for line in raw.splitlines()]
    chain = run['chain']
    assert init['period'] == period and init['hot'] == chain % 2
    assert init['seed'] == 200753 + 256*(period+chain) + 200000*(period == 42)
    assert init['sweeps'] == (96 if init['hot'] else 48)
    assert len(records) == count*5
    fields, digests, accepted = [], [], 0
    for batch in range(count):
        checkpoint, *origins = records[5*batch:5*batch+5]
        assert checkpoint['batch'] == batch and checkpoint['configuration'].endswith('n'+str(4*(batch+1)))
        assert all((r['batch'],r['sha256']) == (batch,checkpoint['sha256']) for r in origins)
        assert [r['origin'] for r in origins] == [0,period//4,period//2,3*period//4]
        decision = [s for s in checkpoint['diagnostics'] if 'Configuration accepted.' in s or 'Configuration rejected.' in s]
        assert len(decision) == 4
        accepted += sum('Configuration accepted.' in s for s in decision)
        fields.append(mean_rows([read_rows(r, period, Fraction(1, 100)) for r in origins]))
        digests.append(checkpoint['sha256'])
    return fields, digests, accepted


def cross(fields):
    pairs = []
    for left, right in combinations(fields, 2):
        top = mean([determinant(left[1],right[2]),determinant(right[1],left[2])])
        bottom = mean([determinant(left[0],right[1]),determinant(right[0],left[1])])
        pairs.append((top, bottom))
    return pairs


def decimal_bounds(value, scale):
    from math import ceil, floor
    return floor(scale*value[0]), ceil(scale*value[1])


def summarize(runs, period, batches):
    expected = {36: list(range(8)), 42: [0,2,3], 48: list(range(4))}[period]
    assert [r['chain'] for r in runs] == expected
    chains = len(expected)
    rows = [measurements(r, period, batches) for r in runs]
    assert len({d for _, digests, _ in rows for d in digests}) == batches*chains
    # Average within each chain before pairing distinct chains.
    pairs = cross([mean_rows(fields) for fields, _, _ in rows])
    top, bottom = [mean(col) for col in zip(*pairs, strict=True)]
    positive = sum(x[0] > 0 for x, _ in pairs)
    negative = sum(x[1] < 0 for x, _ in pairs)
    assert positive + negative == len(pairs)
    if period == 36:
        for batch in range(batches):
            batch_pairs = cross([fields[batch] for fields, _, _ in rows])
            assert all(mean(col)[1] < 0 for col in zip(*batch_pairs, strict=True))

    return (sum(yes for _,_,yes in rows), positive, negative,
            decimal_bounds(top, 10**18), decimal_bounds(bottom, 10**18))


def main():
    data = json.loads(lzma.decompress((here/'rhmc_ward_multiperiod.json.xz').read_bytes()))
    assert data['mass']=='-1/2592'
    assert len({r['job'] for r in data['runs']}) == 15
    expected = {
        36: (156, 6, 22, (-11971873, -11971608), (-29142273, -29141667)),
        42: (12, 2, 1, (427881, 427937), (1362800, 1362915)),
        48: (16, 6, 0, (150784, 150815), (367515, 367569)),
    }
    for period, count in ((36,5), (42,1), (48,1)):
        runs = [r for r in data['runs'] if r['period']==period]
        result = summarize(runs, period, count)
        assert result == expected[period]
        print(period, result)


if __name__ == '__main__':
    main()
