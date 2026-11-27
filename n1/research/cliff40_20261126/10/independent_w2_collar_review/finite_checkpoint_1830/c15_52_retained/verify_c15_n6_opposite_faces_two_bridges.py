from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from subprocess import run
from fractions import Fraction as F
from itertools import product
from math import factorial
from time import monotonic
import signal
signal.signal(signal.SIGALRM, lambda a,b: (_ for _ in ()).throw(TimeoutError("30 s total hard timeout")))
signal.alarm(30)
p=Path(__file__).resolve().parent
q=p/"verify_c15_n6_real_square_partial_elimination.py"
ns={"__file__":str(q)}
exec(compile(q.read_text().split("# Real source fixture:")[0],str(q),"exec"),ns)
B=10**16; S=ns["s"]; scal=S//B
assert scal*B==S
I,pmul,padd,zero,leaf,g=(ns[k] for k in ("I","pmul","padd","zero","leaf","g"))
started=monotonic()
def bscale(a):
 return tuple(v for lo,hi in a for v in (lo//scal,-(-hi//scal)))
def pai(v,k):
 h=g["cb"](v,k);ab=g["edge"](v,k)[0][1];ba=g["edge"](h,k)[0][1]
 for i,j in product(range(58),repeat=2):
    r=pmul(leaf(ab[i][j]),leaf(ba[j][i]))
    yield tuple(ns["mul"](x,I(F(1,64))) for x in r)
def make(side):
 vs=tuple(range(side,16,2))
 anchors=(side,side+2)
 order=tuple((v^12)+side for v in (0,6,10,2,4,8))
 assert set(order)==set(vs)-set(anchors)
 lines=["20 6"]
 for v in vs:
  for k in range(3):
   h=g["cb"](v,k)
   if v>h:continue
   lines.append(f"2 {v} {h}")
   lines.extend(" ".join(map(str,bscale(row))) for row in pai(v,k))
 for v in vs:
    lines.append(f"1 {v}")
    lines.extend(" ".join(map(str,bscale((I(F(w,g["T"])),zero)))) for _,w in g["classes"](g["Ds"][v]))
 lines.append(" ".join(map(str,order)))
 return "\n".join(lines)+"\n"
avec=[]
with TemporaryDirectory(prefix="c15-opposite-face-") as t:
 exe=str(Path(t)/"runner")
 run(["clang++","-O3","-std=c++17","-ftrapv",str(p/"c15_n6_face_boundary_pair.cpp"),"-o",exe],check=True,timeout=12,capture_output=True)
 for side in range(2):
    prep0=monotonic(); data=make(side); prep=monotonic()-prep0
    r=run([exe],input=data,text=True,capture_output=True,check=True,timeout=max(1,26-(monotonic()-started)))
    x=r.stdout.splitlines();assert tuple(map(int,x[0].split()))==(side,side+2) and len(x)==1+58**2
    out=[]
    for line in x[1:]:
        a,b,c,d=(int(i)*scal for i in line.split())
        out.append(((a,b),(c,d)))
    avec.append(out)
    print("actual face",side,"prep sec",round(prep,3),r.stderr.splitlines()[-1],flush=True)

def sumP(xs):
 out=(zero,zero)
 for x in xs:out=padd(out,x)
 return out
# Independent normalized calibration: Bessel/Z and exp(1) bound.
ns2=run_path(str(p/"verify_c15_n6_exact_terminal_plaquette_total.py"))
lo=sum(F(1,factorial(i)) for i in range(61))
hi=lo+F(2,factorial(61))
Zlo,Zhi=ns2["z0"]*lo/8,ns2["z1"]*hi/8
mlo,mhi=ns2["m0"],ns2["m1"]
def frac(x):return F(x[0],S),F(x[1],S)
def report(pair,k):
 eps=(Zlo**k,Zhi**k)
 w,j=map(frac,pair)
 assert w[0]>0 and j[0]>=0
 W=(w[0]/eps[1],w[1]/eps[0]);J=(j[0]/eps[1],j[1]/eps[0])
 Wz=(J[0]-k*mhi*W[1],J[1]-k*mlo*W[0])
 assert W[0]>0 and Wz[0]>0
 sc=(Wz[0]/W[1],Wz[1]/W[0])
 return W,Wz,sc
def fmt(a,n=12):
    base=10**n
    lo=a[0]*base; lo=lo.numerator//lo.denominator
    hi=a[1]*base; hi=-(-hi.numerator//hi.denominator)
    def p(i):return str(i//base)+"."+str(i%base).zfill(n)
    return p(lo),p(hi)
left=report(sumP(avec[0]),24);right=report(sumP(avec[1]),24)
assert left[0][0]<F("1304660095.0161")<left[0][1]
C=list(pai(0,3)); D=list(pai(2,3))
A,B=avec
# Apply two local bridge factors modewise, not the naive 58^4 cross sum.
Q=58
def at(M,i,j):return M[Q*i+j]
T=[sumP(pmul(at(C,i,j),at(B,j,l)) for j in range(Q)) for i,l in product(range(Q),repeat=2)]
U=[sumP(pmul(at(T,i,l),at(D,k,l)) for l in range(Q)) for i,k in product(range(Q),repeat=2)]
out=sumP(pmul(x,y) for x,y in zip(A,U))
# Both contraction formulas with two exact boundary labels apiece.
idx=(0,57)
dense=sumP(pmul(pmul(at(A,i,k),at(B,j,l)),pmul(at(C,i,j),at(D,k,l))) for i,k,j,l in product(idx,repeat=4))
thin_left={ (i,l):sumP(pmul(at(C,i,j),at(B,j,l)) for j in idx) for i,l in product(idx,repeat=2)}
thin=sumP(pmul(at(A,i,k),sumP(pmul(thin_left[i,l],at(D,k,l)) for l in idx)) for i,k in product(idx,repeat=2))
assert all(x[0]<=y[1] and y[0]<=x[1] for x,y in zip(thin,dense))
W,Wz,sc=report(out,52)
for tag,a in (("left W",left[0]),("right W",right[0]),("joined W",W),("joined Wz",Wz),("joined score",sc)):
 print(tag,fmt(a))
print("actual original 24+24+4=52 retained; other 12 seam labels true full Haar; 2*58^3+58^2 cross rows; total sec",round(monotonic()-started,3))

signal.alarm(0)
