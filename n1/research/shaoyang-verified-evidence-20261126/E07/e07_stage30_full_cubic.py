"""Complete cubic vs lifted one-internal-pair fixed-field numerical control."""
from pathlib import Path
from contextlib import redirect_stdout
from runpy import run_path
from inspect import getsource
import io
import numpy as np
from scipy.linalg import expm
root=Path(__file__).resolve().parent
with redirect_stdout(io.StringIO()):
    m=run_path(str(root/"e07_stage30_pointwise.py"))
env=m["run"].__globals__.copy()
env["m"]=-1/2592; env["coupling"]=1.
src=getsource(m["run"])
key="Ks=lL.solve(col)[ind,:]"
assert src.count(key)==1
src=src.replace(key,"Ks=(ld if full_cubic else lL).solve(col)[ind,:]")
exec(compile(src,"<local full cubic comparison>","exec"),env)
sites,step,gen=map(m.__getitem__,("sites","step","gen"))
x,y=(0,)*4,(1,)*4
e=((0,0,1,1),2); f=((0,0,1,2),2)
U0={(z,j):np.eye(2) for z in sites for j in range(4)}
for z in (x,y):U0[step(z,2,1),1]=expm(.012*gen[2])
vals=[]
for s,t in ((0,0),(.006,0),(0,.007),(.006,.007)):
    U=U0.copy(); U[e]=expm(-2*s*gen[2]); U[f]=expm(-2*t*gen[2])
    vals.append([])
    for complete in (False,True):
        env["full_cubic"]=complete
        _,B,_,_=env["run"](U)
        vals[-1].append(B[2])
M=vals[3][0]+vals[0][0]-vals[1][0]-vals[2][0]
Q=vals[3][1]+vals[0][1]-vals[1][1]-vals[2][1]
print("isolated lift component",M[2,0],"norm",np.linalg.norm(M))
print("full original cubic component",Q[2,0],"norm",np.linalg.norm(Q))
print("complementary Wick contribution", (Q-M)[2,0], "norm", np.linalg.norm(Q-M))
assert np.linalg.norm(M-Q)>1e-16
