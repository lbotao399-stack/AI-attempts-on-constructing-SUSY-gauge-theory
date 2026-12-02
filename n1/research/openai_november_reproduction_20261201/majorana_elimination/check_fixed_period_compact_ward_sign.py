"""Outward interval test of the full compact ordered Ward mass on the physical cap."""

from fractions import Fraction as F
from pathlib import Path
import runpy


source = runpy.run_path(str(Path(__file__).with_name('check_finite_thermal_negative_ward.py')))
thermal_ward = source['thermal_ward']
enclose = source['rational_enclosure']
iv = source['iv']


if __name__ == '__main__':
    iv.dps = 42
    brackets = {39:(-360841,-360839), 42:(-265250,-265247), 45:(-199450,-199447)}
    for period in (36,39,42,45):
        def evaluate(mass):
            return thermal_ward(period,mass,compact_holonomy=True)
        cap = iv.mpf([-1,1])/2592
        _,den,_,slope,ratio_slope = thermal_ward(period,cap,compact_holonomy=True,with_ratio_slope=True)
        assert den > iv.mpf(18)/100 and slope > iv.mpf(17)/100
        print(period,'10^4 times the full-cap slope bounds:',enclose(ratio_slope,10**4),flush=True)
        assert ratio_slope > iv.mpf(1)/2
        endpoint_values = []
        for m in (F(-1,2592),F(1,2592)):
            num,den,ratio,_ = evaluate(m)
            assert den > 0 and ((num > 0) if period == 36 or m > 0 else (num < 0))
            endpoint_values.append(enclose(ratio,10**12))
        print(period,'10^12 times ordered Ward masses at the two endpoints:',endpoint_values,flush=True)
        if period in brackets:
            lo,hi=brackets[period]
            assert evaluate(F(lo,10**9))[0] < 0 < evaluate(F(hi,10**9))[0]
            print('10^9 times the compact root is in',brackets[period],flush=True)
    rows = thermal_ward(36,F(-1,2592),return_rows=True,compact_holonomy=True)
    determinant = rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]
    norm = iv.sqrt(sum(x*x for row in rows for x in row))
    assert determinant > iv.mpf(30)/10**6 and determinant/norm > iv.mpf(19)/250000
    print('First lower-endpoint compact spin-matrix distance exceeds 19/250000.')
