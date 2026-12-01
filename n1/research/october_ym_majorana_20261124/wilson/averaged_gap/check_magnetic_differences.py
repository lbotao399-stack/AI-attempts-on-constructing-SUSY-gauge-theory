"""Reconstruct both magnetic spins at three separations, retaining all temporal origins."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
import lzma
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from replay_adjoint_time_orbit import add, intersection, number, scale


def records(path):
    prefix,*entries = lzma.decompress(path.read_bytes()).decode('ascii').split('running_field ')
    assert not prefix
    result = {}
    for entry in entries:
        head,*lines = entry.splitlines()
        assert head not in result
        result[head] = lines
    return result


def read_planes():
    original = here/'ward_adjoint48.xz'
    extra = here/'ward_magnetic_differences48.xz'
    assert sha256(original.read_bytes()).hexdigest()=='d3b48e78d2a012382c95ac455ba7d98fffa9304deee722bb5f96f34fbf02ff7f'
    assert sha256(extra.read_bytes()).hexdigest()=='ab847ed703b910a14dbbee4431fbc59b40cd327eff1f674a9e322bd8021fbcff'
    reference = records(original)
    result = {}
    for head,lines in records(extra).items():
        n,seed,hot,sweeps,origin,lo,hi,gap = head.split()
        hot,origin = int(hot),int(origin)
        assert int(n)==48 and int(seed)==30004800+hot and int(sweeps)==48
        sign = 1 if number(lo)>0 else -1
        assert number(lo)<=Fraction(sign,2592)<=number(hi) and number(gap)>Fraction(1,2592)
        assert [l for l in lines if not l.startswith('cert_plane_gram ')]==[
            l for l in reference[head] if not l.startswith('cert_plane_gram ')]
        readings = {}
        for line in lines:
            if not line.startswith('cert_plane_gram '):
                continue
            _,_,shift,spin,left,right,*bounds=line.split()
            key=16+int(shift),int(spin)
            assert left==right=='B' and key not in readings
            a,b,c,d = map(number,bounds)
            assert a<=b and c<=0<=d
            readings[key] = (a,b),(c,d)
        assert set(readings)==set(product((18,19,20,28,29,30),(-1,1)))
        result[hot,sign,origin]=readings
    assert set(result)==set(product((0,1),(-1,1),range(30)))
    return result


def orbit(data,hot,sign,spin,lag):
    boxes=[]
    duplicates=0
    for origin in range(48):
        direct = data.get((hot,sign,origin),{}).get((lag,spin))
        reverse = data.get((hot,sign,(origin+lag)%48),{}).get((48-lag,-spin))
        assert direct or reverse
        if direct and reverse:
            duplicates+=1
            intersection(direct[1],scale(reverse[1],-1))
        boxes.append(intersection(direct[0] if direct else None,reverse[0] if reverse else None))
    assert duplicates==12
    return scale(add(*boxes),Fraction(1,48))


def main():
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    data=read_planes()
    for hot,sign,spin in product((0,1),(-1,1),(-1,1)):
        left,center,right=[orbit(data,hot,sign,spin,u) for u in (18,19,20)]
        upper=add(left,scale(center,-2),right)[1]
        assert upper< -Fraction(189000 if spin==1 else 1380000,10**15)
        print(hot,sign,spin,(upper*10**15).__ceil__())


if __name__=='__main__':
    main()
