"""Replay the three-clock full-source test on the two matched period-36 descendants per parent."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import lzma
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_heavy_ward_reflection import readings
from check_rhmc_ward_continued_fields import certified
from check_rhmc_ward_first_batches import mean
from check_ward_scalar_clock_orbits import ordered_wronskians, three_clock_boxes
from check_ward_thermal_planes import certified_planes

packet = here/'ward_matched_full_clocks36.json.xz'
shifts = range(-2,3)


def project(receipts):
    """Keep the five required lags and all direct solve checks from each original return."""
    meta = json.loads((receipts/'meta.json').read_bytes())
    output = {}
    tags = {'converted','spatial_floor','solve','plane_solve','row','cert_row','cert_residual'}
    for i in range(8):
        for end in ('minus','plus'):
            name = f'b08-pair04-0-{i}-{end}'
            item = meta[name]
            packed = (receipts/(name+'.xz')).read_bytes()
            raw = lzma.decompress(packed)
            assert len(packed) == item['bytes'] and sha256(packed).hexdigest() == item['packed']
            assert sha256(raw).hexdigest() == item['raw'] and raw.endswith(b'\n')
            lines = raw.splitlines(keepends=True)
            header, field = map(json.loads, lines[:2])
            records = []
            for line in lines[2:]:
                rec = json.loads(line)
                ward = rec.pop('ward')
                assert ward.count('cert_plane_gram ') == 288
                kept = []
                for entry in ward.splitlines():
                    words = entry.split()
                    if words and (words[0] in tags or
                                  (words[0] == 'cert_plane_gram' and int(words[2]) in shifts)):
                        kept.append(entry)
                records.append(dict(**rec, raw_sha=sha256(line).hexdigest(),
                                    ward_sha=sha256(ward.encode()).hexdigest(),
                                    marks='\n'.join(kept)+'\n'))
            output[name] = dict(account=item['account'], exit=item['exit'], raw_sha=item['raw'],
                                header=header, field=field, records=records)
    return output


def verify(data):
    earlier = json.loads(lzma.decompress((here/'ward_origin_poles36.json.xz').read_bytes()))
    expected = {
        (-1,True): [(-225896020,-225890697),(-42685161,-42682546),(-8372577,-8371198)],
        (-1,False): [(-266086759,-266081430),(-50223502,-50220885),(-10158115,-10156736)],
        (1,True): [(-223145918,-223140921),(-42137663,-42135211),(-8257929,-8256637)],
        (1,False): [(-262852970,-262847966),(-49583780,-49581325),(-10020017,-10018724)],
    }
    jobs = set()
    field_hashes = set()
    assert len(data) == 16
    for sign, label in [(-1,'minus'),(1,'plus')]:
        fields = []
        for chain in range(8):
            name = f'b08-pair04-0-{chain}-{label}'
            entry = data[name]
            job,state,cores,seconds = entry['account'].split('|')
            assert entry['exit'] == '0' and state == 'COMPLETED' and cores == '32' and int(seconds)>0
            jobs.add(job)
            original = earlier['runs'][name]
            assert [entry['header'],entry['field']] == original[:2]
            field_sha = entry['field']['sha256']
            field_hashes.add(field_sha)
            records = entry['records']
            assert [r['origin'] for r in records] == [z//4+9*(z%4) for z in range(36)]
            totals = {}
            for index, record in enumerate(records):
                assert record['field_sha256'] == field_sha
                assert all(len(bytes.fromhex(record[k])) == 32 for k in ('raw_sha','ward_sha'))
                if index < 8:
                    assert record['raw_sha'] == original[2+index]['raw_line_sha']
                    assert record['ward_sha'] == original[2+index]['ward_sha']
                marks = record['marks']
                rows = certified(marks, record['origin'], 36, sign)
                planes = certified_planes(marks, F(sign,2592), shifts)
                readings(planes,rows)
                for key,(real,_) in planes.items():
                    totals.setdefault(key,[]).append(real)
            assert all(len(values)==36 for values in totals.values())
            fields.append({key:mean(values) for key,values in totals.items()})
        for error in (F(0), F(95843,10**12)):
            ordered = ordered_wronskians(fields, (11,12,13), error)
            for distinct in (True, False):
                boxes = three_clock_boxes(ordered,len(fields),distinct)
                if error == 0:
                    assert boxes == expected[sign,distinct]
                    print(label, 'distinct' if distinct else 'with replacement', boxes)
                else:
                    assert all(hi < 0 for lo,hi in boxes)
    assert len(jobs) == len(field_hashes) == 16


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipts',type=Path,help='also compare with the 16 full Slurm archives')
    args = parser.parse_args()
    packed = packet.read_bytes()
    assert sha256(packed).hexdigest() == 'a6e90ca034dfa92dabb8aa42467dbae91b459570034ebf6b59924a57d2387fc0'
    data = json.loads(lzma.decompress(packed))
    if args.receipts:
        assert project(args.receipts) == data
    verify(data)
