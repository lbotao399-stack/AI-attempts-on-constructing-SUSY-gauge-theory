from fractions import Fraction as F
from pathlib import Path
from itertools import combinations, product
from math import isqrt, factorial
import hashlib,sys,json
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p))
from wilson_gauge import geometry
xyz,fw,bw=geometry(6)
P=[]
for x in range(216):
    for i,j in combinations((1,2,3),2):
        P.append(frozenset(((x,i),(int(fw[x,i]),j),(int(fw[x,j]),i),(x,j))))
S={(x,1) for x in range(216) if (int(xyz[x][2])+int(xyz[x][3]))%2==0}
assert len(S)==108 and all(len(S&Q)<=1 for Q in P)
for x,_ in S:
    e=(x,1); ep=(int(fw[x,2]),1)
    assert sum(e in Q and ep in Q for Q in P)==1
unit=10**18
def down(x):return F(int(x*unit),unit)
def up(x):return F(int(x*unit)+1,unit)
def rt(x):return F(isqrt(int(x*unit*unit)),unit)
def elo(x):return down((1-24*x*x/256)**256)
def ehi(x):return up((1+24*x*x/256)**(-256))
def integral(L,M=128):
    h=L/M;lo=F(0);hi=F(0)
    for m in range(M):
        a=m*h;b=(m+1)*h
        lo+=down(2*a*a*rt(2-b*b)*elo(b))*h
        hi+=up(2*b*b*(rt(2-a*a)+F(1,unit))*ehi(a))*h
    return lo,hi
D=integral(F(1,2))[0]; caps=[]
for d,xmax,target in [(F(1,5),F(143,1000),F(1,4)),(F(3,10),F(215,1000),F(11,20))]:
    assert 1-xmax*xmax>0 and (1-xmax*xmax)**2 < 1-d*d
    r=integral(xmax)[1]/D
    assert r<target; caps.append(float(r))
def b(m,t):
    z=t/2;s=z**m/factorial(m);a=s
    for k in range(1,33):a*=z*z/(k*(m+k));s+=a
    ratio=z*z/(33*(m+33)); return s,s+a*ratio/(1-ratio)
for t,d in [(F(8,5),F(27,100)),(F(12,5),F(52,100))]:
    _,i1=b(1,t);i2,_=b(2,t)
    logtest=t*i2/i1-d
    assert logtest>0 and sum(logtest**k/factorial(k) for k in range(22))>2*i1/t
E=F(27,100)*F(3,4)+F(25,100)*F(9,20)
assert E==F(315,1000) and E*5*108>73*F(233,100)
assert sum(F(233,100)**k/factorial(k) for k in range(18))>10
den=b(1,F(8))[1]
aL=[F(1)]+[down((n+1)*(b(n+1,F(8))[0]/den)**6) for n in range(1,9)]
SL=sum((n+1)*x for n,x in enumerate(aL))
mL=sum(aL[i]*aL[j]*aL[k] for i,j,k in product(range(len(aL)),repeat=3)
       if abs(i-j)<=k<=i+j and (i+j+k)%2==0)
assert SL>F(263,100) and mL>F(573,250)
assert F(263,100)**3*F(573,250)**215>10**78
assert F(251,1000)/(1+3*F(251,1000))/54<F(1,100)
print(json.dumps(dict(status='PASS',noncohabiting_spatial_links=len(S),conditional_companion_staples=1,
    cap_probability_upper=[round(i,9) for i in caps],conditional_KL_lower=str(E),
    scalar_Renyi6_density_factor_lower='1e73',Q_lower='1e-113',
    matched_fractional_ALT_and_source_bound_ceiling='1e-163',actual_thermal_ratio_resolved=False),indent=2))
