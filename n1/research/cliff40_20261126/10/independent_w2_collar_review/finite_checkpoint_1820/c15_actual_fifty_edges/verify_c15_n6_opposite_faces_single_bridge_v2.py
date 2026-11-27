from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from subprocess import run
from fractions import Fraction as F
from itertools import product
from math import factorial
from time import monotonic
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
 anchor=side
 order=tuple((v^14)+side for v in (0,6,10,2,4,8,12)) 
 assert anchor not in order and set(order)==set(vs)-{anchor}
 lines=["20 7"]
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
 run(["clang++","-O3","-std=c++17","-ftrapv",str(p/"c15_n6_face_boundary_vector.cpp"),"-o",exe],check=True,timeout=12,capture_output=True)
 for side in range(2):
    prep0=monotonic(); data=make(side); prep=monotonic()-prep0
    r=run([exe],input=data,text=True,capture_output=True,check=True,timeout=30)
    x=r.stdout.splitlines();assert int(x[0])==side and len(x)==59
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
out=(zero,zero)
for (i,j),edge in zip(product(range(58),repeat=2),pai(0,3)):
 out=padd(out,pmul(pmul(avec[0][i],avec[1][j]),edge))
W,Wz,sc=report(out,50)
for tag,a in (("left W",left[0]),("right W",right[0]),("joined W",W),("joined Wz",Wz),("joined score",sc)):
 print(tag,fmt(a))
print("actual original 24+24+2 retained; other 14 seam labels true full Haar; 3364 cross rows; total sec",round(monotonic()-started,3))
