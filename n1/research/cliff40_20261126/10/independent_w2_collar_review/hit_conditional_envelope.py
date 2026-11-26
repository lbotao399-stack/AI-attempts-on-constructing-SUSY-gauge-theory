"""Exact central-link cancellation fixture; conditional concentration arithmetic."""
from itertools import product
from decimal import Decimal as D, localcontext
e=(0,0,0,0)
def step(x,j,s=1):
    return x[:j]+(x[j]+s,)+x[j+1:]
# The unoriented underlying edge of an oriented step.
def edge(x,j,s):
    return (x,j) if s==1 else (step(x,j,-1),j)
paths=[]
for j in range(1,4):
    for sign in (-1,1):
        b=step(e,j,sign)
        c=step(b,0)
        paths.append([edge(e,j,sign),edge(b,0,1),edge(c,j,-sign)])
assert len({f for P in paths for f in P})==18
assert all((e,0) not in P for P in paths)
field={P[1]:(1 if i<3 else -1) for i,P in enumerate(paths)}
staples=[field.get(P[0],1)*field[P[1]]*field.get(P[2],1) for P in paths]
assert staples==[1,1,1,-1,-1,-1] and sum(staples)==0
print("underlying 6 distinct staple paths, 18 distinct link reads, signed SU(2) center staples:",staples)
with localcontext() as ctx:
    ctx.prec=90
    p=(D(4)*6545663)**-6
    for cap,g in [("8e-10",D("2.7162443621016803973e-29")),
                  ("2.668113e-7",D("1.0076542328743669869e-21"))]:
        ratio=p*g/((1-p)*(1-g))
        print("cap",cap,"q<=p from two-zone envelope needs M_bad/m_good <=",
              format(ratio,'.16E'),"minimum conditional log-oscillation if q<=p",format(-ratio.ln(),'.12f'))
