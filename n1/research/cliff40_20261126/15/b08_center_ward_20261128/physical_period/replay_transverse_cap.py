"""Certify the effective-odds sign and denominator before restoring the bare weights."""
from fractions import Fraction as F
import json
from pathlib import Path

from replay_complete_curve import mean_curve
from replay_heavy_orbit import center_error,determinant,enclose
from replay_mass_curve import add,cross,evaluate,read_curves,records
from replay_orbits import exact_bounds

ROOT=Path(__file__).resolve().parent
ZERO=(F(0),F(0))

def curve(path,identity,digest):
    fields=read_curves(path,True)
    assert set(fields)=={(*identity,i) for i in range(identity[0])}
    for sha,raw in records(path,True):
        assert sha.decode()==digest
        floor=F(float.fromhex(raw.splitlines()[0].split()[-1].decode()))-F(1,2592)
        assert floor>F(1,1024)
    return mean_curve(list(fields.values()))

def coefficients(first,second,channel):
    # For the Ward denominator, c1 tau2-c2 tau1 is the reversed determinant.
    rows=[first,second]
    p=[ZERO]*3
    for i,u in enumerate(rows):
        for j,v in enumerate(rows):
            value=determinant(u[channel:channel+2],v[2:4])
            if channel==0:value=(-value[1],-value[0])
            p[i+j]=add(p[i+j],value)
    return p

def value(poly,odds):
    return add(poly[0],cross(odds,add(poly[1],cross(odds,poly[2]))))

def endpoints39(path,digest):
    groups={sign:{} for sign in (-1,1)}
    for sha,raw in records(path,True):
        assert sha.decode()==digest
        pair=[]
        for field in raw.decode().split('field ')[1:]:
            head,*lines=field.splitlines()
            words=head.split()
            assert tuple(map(int,words[:4]))==(39,17102000,0,16)
            sign=1 if float(words[4])>0 else -1
            assert float(words[4])==float(F(sign,2592))
            origin,=[int(line.split()[1]) for line in lines if line.startswith('time_origin ')]
            gap,=[F(float.fromhex(line.split()[1])) for line in lines if line.startswith('spatial_gap ')]
            assert gap-F(1,2592)>F(1,1024) and origin not in groups[sign]
            rows=exact_bounds(lines)
            groups[sign][origin]=[entry for row in rows for entry in (row[:2],row[2:])]
            pair.append((sign,origin))
        assert len(pair)==2 and pair[0]==(-pair[1][0],pair[1][1])
    result={}
    for sign,group in groups.items():
        assert set(group)==set(range(39))
        result[sign]=[(sum(v[0] for v in channel)/39,sum(v[1] for v in channel)/39)
                        for channel in zip(*group.values(),strict=True)]
    return result

def main():
    data=json.loads((ROOT/'heavy_orbit_rows.json').read_text())
    prices = json.loads((ROOT/'surface_prices.json').read_text())
    cold=curve(ROOT/'complete_cold36.xz',(36,16000320,0,8),data['36c8']['field'])
    hot=curve(ROOT/'complete_hot36.xz',(36,16000321,1,8),data['36h8']['field'])
    strip=(F(2,3),F(71,100))
    for i in range(32):
        cell=(F(i,16)-1,F(i+1,16)-1)
        first,second=evaluate(cold,cell),evaluate(hot,cell)
        p=coefficients(first,second,4)
        assert p[0][1]<0<p[2][0]
        assert value(p,(strip[0],)*2)[1]<0<value(p,(strip[1],)*2)[0]
        assert value(coefficients(first,second,0),strip)[1]<-2000*F(1,10**18)*(1+strip[1])**2
    print('36: numerator brackets and negative denominator on the full cap and odds strip.')
    other=curve(ROOT/'cold36_fortyeight.xz',(36,17100100,0,48),data['36c48']['field'])
    strip=(F(1,4),F(1,3))
    radius = max(center_error(prices, identity, data[label]['field'], 576*1024)
                 for identity, label in [((36,16000320,0,8),'36c8'), ((36,17100100,0,48),'36c48')])
    for i in range(32):
        cell=F(i,16)-1,F(i+1,16)-1
        first,second=([enclose(v,radius) for v in evaluate(c,cell)] for c in (cold,other))
        p=coefficients(first,second,4)
        assert p[0][1]<0<p[2][0]
        assert value(p,(strip[0],)*2)[1]<0<value(p,(strip[1],)*2)[0]
        assert value(coefficients(first,second,0),strip)[0]>F(1,10**14)*(1+strip[1])**2
    print('36: the two cold fields bracket a root on the full cap after all center signs.')
    cold=curve(ROOT/'complete_cold39.xz',(39,16000322,0,8),data['39c8']['field'])
    other=endpoints39(ROOT/'cold39_sixteen_endpoints.xz',data['39c16']['field'])
    strip=(F(1),F(11,10))
    # All-center corrections: 2*576*1024 times the uniform defect probability.
    center_radius = max(center_error(prices, identity, data[label]['field'], 576*1024)
                        for identity, label in [((39,16000322,0,8),'39c8'), ((39,17102000,0,16),'39c16')])
    # Away from the endpoint by at most 2^-53 in 2592*m.
    derivative=F(576*1024**2,2592)
    for sign in (-1,1):
        cell=(F(-1),F(-1)+F(1,2**53)) if sign<0 else (F(1)-F(1,2**53),F(1))
        first=[enclose(v,center_radius) for v in evaluate(cold,cell)]
        second=[enclose(v,center_radius+derivative/2**53) for v in other[sign]]
        p=coefficients(first,second,4)
        assert p[0][1]<0<p[2][0]
        assert value(p,(strip[0],)*2)[1] < -120*F(1,10**18)*(1+strip[0])**2
        assert value(p,(strip[1],)*2)[0] > 60*F(1,10**18)*(1+strip[1])**2
        assert value(coefficients(first,second,0),strip)[0]>38000*F(1,10**18)*(1+strip[1])**2
    print('39: both endpoint intervals, all center lifts, positive denominator on the odds strip.')
    other = curve(ROOT / 'cold39_sixteen.xz', (39, 17102000, 0, 16), data['39c16']['field'])
    scale = 10**18
    for i in range(32):
        cell = F(i, 16) - 1, F(i + 1, 16) - 1
        first, second = [[enclose(v, center_radius) for v in evaluate(field, cell)]
                         for field in (cold, other)]
        p = coefficients(first, second, 4)
        assert p[0][1] < 0 < p[2][0]
        assert scale * value(p, (strip[0],) * 2)[1] < -119 * (1 + strip[0])**2
        assert scale * value(p, (strip[1],) * 2)[0] > 52 * (1 + strip[1])**2
        assert scale * value(coefficients(first, second, 0), strip)[0] > 38825 * (1 + strip[1])**2
    print('39: cold 8/16, 78 mass curves, all center lifts and positive denominators on the full cap.')

if __name__=='__main__':
    main()
