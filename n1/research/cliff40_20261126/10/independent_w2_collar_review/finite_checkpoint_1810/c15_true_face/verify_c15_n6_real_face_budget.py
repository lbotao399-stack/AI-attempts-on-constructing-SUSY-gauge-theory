from pathlib import Path
from runpy import run_path
from subprocess import run,TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic
from itertools import product
from fractions import Fraction as F
p=Path(__file__).resolve().parent
old=p/"verify_c15_n6_real_square_partial_elimination.py"
ns={"__file__":str(old)}
exec(compile(old.read_text().split("# Real source fixture:")[0],str(old),"exec"),ns)
scale=ns["s"]; S=10**16
I=ns["I"]; mul=ns["mul"]; pmul=ns["pmul"]; div=ns["div"]; sub=ns["sub"]
g=ns["g"]; leaf=ns["leaf"]; one=ns["one"]; zero=ns["zero"]
assert scale%S==0; f0=scale//S
started=monotonic()
# x3 = 0, retain all axes 0,1,2. Other actual 40 edges exactly Haar-marginalized.
vs=tuple(range(0,16,2)); pair_list=[]
raw=tuple((v,a) for v in vs for a in range(3));assert len(raw)==24
alg=run_path(str(p/"verify_c15_e05_shared_frame_elimination.py"))
order=tuple(v for v,w in alg["order"](raw) if v in vs)
def small(a):
    return tuple(v for lo,hi in a for v in (lo//f0,-(-hi//f0)))
for v,a in raw:
    h=g["cb"](v,a)
    if v>h:continue
    lv=g["edge"](v,a)[0][1]; lh=g["edge"](h,a)[0][1]
    rows=[]
    for i,j in product(range(58),repeat=2):
        x=pmul(leaf(lv[i][j]),leaf(lh[j][i]))
        x=tuple(mul(a,I(F(1,64))) for a in x)
        rows.append(small(x))
    pair_list.append(((v,h),rows))
assert len(pair_list)==12
for v in vs:
    cc=g["classes"](g["Ds"][v])
    pair_list.append(((v,),[small((I(F(w,g["T"])),zero)) for _,w in cc]))
lines=["20 8"]
for ids,rows in pair_list:
    lines.append(" ".join(str(v) for v in (len(ids),*ids)))
    lines.extend(" ".join(str(v) for v in row) for row in rows)
lines.append(" ".join(map(str,order)))
print("actual source leaves and twelve exact parallel pairs built",round(monotonic()-started,3),"secs; order",order,flush=True)
with TemporaryDirectory(prefix="c15-face-elim-") as t:
    exe=str(Path(t)/"runner")
    run(["clang++","-O3","-std=c++17","-ftrapv",str(p/"c15_n6_face_elimination.cpp"),"-o",exe],check=True,timeout=12)
    try:
        c=run([exe],input="\n".join(lines)+"\n",text=True,capture_output=True,check=True,timeout=30)
    except TimeoutExpired as e:
        print("fixed timeout exceeded",e.stderr,flush=True); raise
    print(c.stderr,end="")
a,b,c,d=map(int,c.stdout.split())
print("raw scaled bounds:",a,b,c,d,flush=True)
cal=run_path(str(p/"verify_c15_n6_exact_terminal_plaquette_total.py"))
def en(a,b):return I(a)[0],I(b)[1]
Z=en(cal["z0"],cal["z1"])
m=en(cal["m0"],cal["m1"])
Z_eight=mul(mul(ns["exp02"](one),Z),I(F(1,8)))
N=ns["xpow"](Z_eight,24)
W,J=div((a*f0,b*f0),N),div((c*f0,d*f0),N)
Wz=sub(J,mul(mul(I(24),m),W))
def dec(x):
    return tuple(("-" if v<0 else "")+str(abs(v)//scale)+"."+str(abs(v)%scale).zfill(23) for v in x)
print("W",dec(W),"Wz",dec(Wz),"score",dec(div(Wz,W)))
assert W[0]>0 and Wz[0]>0
print("actual 58-class face; 24 retained labels, 40 actually marginalized; no fine-law solve",flush=True)
