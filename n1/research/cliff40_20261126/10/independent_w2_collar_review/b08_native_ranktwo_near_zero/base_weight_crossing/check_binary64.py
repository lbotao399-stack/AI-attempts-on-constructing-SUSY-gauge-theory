from fractions import Fraction as Q
import json,hashlib
from pathlib import Path
m=-Q(1,5184); mtol=Q(1,10**18)
m64=Q(-1/5184); dec=Q('-0.00019290123456790122')
assert abs(m64-m)<mtol and abs(dec-m)<mtol
rows=[]
for e in (Q(109,2000),Q(547,10000)):
    g=Q(1,8)-e-abs(m)-mtol
    assert g>Q(7,100)
    Fcap=(e+abs(m)+mtol)/(e*e)+1/g
    deriv=(1+e*e/(g*g))/(e*e)
    assert Fcap<34 and deriv<1000
    # f=a_bar²-h²+b²; each coordinate changes by ≤ norm ΔF.
    Fdiff=mtol*deriv
    df=6*Fcap*Fdiff
    assert df<Q(21,10**14)<Q(1,10**7)
    rows.append(dict(eps=str(e),gap_lower=str(g),F_norm_cap=float(Fcap),F_derivative_cap=float(deriv),
        f_additional_perturbation_cap=float(df)))
# Even with every link in a four-word plaquette varying the common path witnesses persist.
width=Q(1,10**4)
assert Q(1,1000)-4*width>0 and Q(1,1000)-2*width>0
ref=Path('replay.jsonl').read_bytes()
assert hashlib.sha256(ref).hexdigest()=='2621cc1325ae667de8d09cc7ff8e70e736f3f13023553ea75b5f50d11aa32e76'
print(json.dumps(dict(status='PASS',scope='replayed saved N2 endpoint columns only; no solver, field chain, or Git',
 native_m_b_binary=str(m64),m_b_distance=float(abs(m64-m)),valid_m_b_band=str(mtol),rows=rows,
 pathology='raw vacuum weight finite first, infinite second moment',particular_mark_SNIS_variance='NOT CERTIFIED'),indent=2))

