import os, importlib.util
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
def load(reflect):
    if reflect:os.environ["B08_REFLECTED"]="yes"
    else:os.environ.pop("B08_REFLECTED",None)
    s=importlib.util.spec_from_file_location('f'+str(reflect),Path(__file__).with_name("face.py"))
    a=importlib.util.module_from_spec(s);s.loader.exec_module(a)
    return a
def row(x,proj,kind):
    coeff=defaultdict(F)
    for t,coef in [(11,F(-1,2)),(13,F(1,2))]:
        for dx,cl in x.arms[t].items():
            for a,u in x.deck(cl,kind):
                for b in (0,1,2,4,8):
                    for c,v in x.deck(x.source,'c'):
                        z,k=x.gp((proj,a,b,c))
                        if z==0:coeff[t,dx,b]-=coef*4*k*u*v
    return coeff
a,b=load(False),load(True)
assert a.wilson_price()==b.wilson_price()==62
for proj in (0,1):
    x,y=row(a,proj,'tau'),row(b,proj,'tau')
    assert x and all(x[k]==-y[k] for k in set(x)|set(y))
    assert a.source and b.source
print('PASS exact matched Wilson price and opposite tau rows at fixed original source')
