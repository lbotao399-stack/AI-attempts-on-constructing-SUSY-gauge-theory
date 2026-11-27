from fractions import Fraction as Q
from pathlib import Path
from contextlib import redirect_stdout
import io,runpy,json,csv,math
with redirect_stdout(io.StringIO()):
 f=runpy.run_path('native48_ladder_near720_global_Haar_jets.py')
m=f['m']; cc=f['cc']; wires=f['wires']
def add(A,B):return tuple(x+y for x,y in zip(A,B))
def C(cap):
 p,c,r=cc[cap]
 d=4
 if d<len(c):return c
 E=f['complex_error']
 p4=min(E(Q(j,20),Q(cap))*Q(d*20,j)**d for j in range(1,49))
 return c+[p4+sum(math.comb(d,i)*c[i] for i in range(d))]
one=(Q(1),0,0,0,0,0)
G=one;gmin=Q(1)
for cap,on in wires:
 c0,c1,c2,c3=cc[cap][1];gmin*=1-c0
 e=(1+c0,on*c1,on*(c2+c1)/2,cap*c1,on*(c2*cap+c1),
        on*(c3*cap+c2*cap+2*c2+c1)/2)
 G=m(G,e)
d0=max(G[0]-1,1-gmin); delta=G[0]-gmin
G0=(d0,*G[1:])
def jet(a,cap,on):
 v,j,g,q=a
 return (v,on*j,on*(g+j)/2,cap*j,on*(g*cap+j),on*(q*cap+g*cap+2*g+j)/2)
def L4(cap):
 c=C(cap);s=1-c[0]
 x,y,z,t=(a/s for a in c[1:])
 return (x,y+x*x,z+3*y*x+2*x**3,t+4*z*x+3*y*y+12*y*x*x+6*x**4)
P=(Q(1),Q(2),Q(6),Q(26))
# Direct conditional vector mean for unweighted Haar and difference to finite rule.
A,B=jet(P,6,1),jet(P,6,0)
a,b=jet(L4(6),6,1),jet(L4(6),6,0)
rho=(Q(1),Q(6),Q(21),Q(352),Q(2118),Q(7431))
rmax=(Q(1),Q(6),Q(21),Q(352),Q(2118),Q(7431))
sqrt3=Q(1)
J=[
 [one,(0,)*6],
 [tuple(sqrt3*x for x in m(A,B)),tuple(sqrt3*x for x in add(add(m(a,B),m(A,b)),m(a,b)))]
]
def pad_end(row,col):
 k,dk=J[col]
 if row:
  left=(Q(4),0,0,Q(8),0,0) # actual left auxiliary first-radial derivatives
  k,dk=m(k,left),m(dk,left)
 raw_error=m(add(m(k,G0),m(G,dk)),rho)
 # Both law conversions' raw signed coefficient and derivative pads, including denominator conversion.
 # Pointwise endpoint weight errors for each ratio numerator <=1e-9, k <=1e-8,
 # after bounded signed projection, 2 law conversions.
 e=(Q('1e-9'),0,0,Q('1e-8'),0,0)
 edge=m(e,rho)
 return tuple((y+2*z)*(1+Q('1e-8')) for y,z in zip(raw_error,edge))
Z=(Q(0),Q(0));E=(Q(1),Q(1))
def pl(x,y):return x[0]+y[0],x[1]+y[1]
def mi(x,y):return x[0]-y[1],x[1]-y[0]
def mu(x,y):return min(a*b for a in x for b in y),max(a*b for a in x for b in y)
def dv(x,y):assert y[0]>0;return mu(x,(1/y[1],1/y[0]))
def addm(A,B):return tuple(pl(x,y) for x,y in zip(A,B))
def mm(A,B):
 return tuple(sumI(mu(A[i],B[n-i]) for i in range(6) if 0<=n-i<6 and i//3+(n-i)//3<2 and i%3+(n-i)%3<3) for n in range(6))
def sumI(it):
 r=Z
 for a in it:r=pl(r,a)
 return r
def inflate(A,p):return A[0]-p,A[1]+p
def pr(A,p=12):
 z=10**p;l=(A[0]*z)//1;u=-(-A[1]*z//1)
 return [float(Q(l,z)),float(Q(u,z))]
def mnorm(A):
 return max(map(abs,A))
def parse_pad(x):return inflate(tuple(Q(v) for v in x),Q('1e-16')*max(abs(Q(v)) for v in x))
raw={}
for s in Path('native48_ladder_near_radialpair720.jsonl').read_text().splitlines():
 z=json.loads(s,parse_float=Q)
 raw[z['row_l'],z['col_l']]=tuple(parse_pad(x) for x in z['jets'])
assert set(raw)=={(0,0),(1,0),(0,1),(1,1)}
allbox={};records=[]
for (i,j),A in raw.items():
  A0=tuple(dv(x,raw[0,0][0]) for x in A)
  v=pad_end(i,j)
  pred=[inflate(x,e+d0*mnorm(x)+2*Q('1e-9')*mnorm(x)) for x,e in zip(A0,v)]
  # Sharpen all value intervals by exact covariance range on the same positive conditional law.
  # Delta K at cap 6 for two right-end means, multiplying optional left angular-bound factor.
  kmax=Q(4)**i
  correction=delta*kmax/(2*gmin) + j*kmax*2*L4(6)[0] + Q('1e-9')
  pred[0]=inflate(A0[0],correction)
  assert pred[0][0]>0
  pred[1]=pred[4]=Z
  records.append(dict(row=i,col=j,atomic=[pr(x) for x in A0],haar=[pr(x) for x in pred],
                      raw_error_majorants=list(map(float,v))))
  allbox[i,j]=tuple(pred)
# Use the scalar mixed proof to pin raw s²k recursively, same P00 fixed scaling.
gk=json.load(open('native48_ladder_near720_global_Haar_jets.json'),parse_float=Q)['global_k']['Haar']
V0,K0,M0=map(tuple,gk)
# source receipt order k,ss,mixed
A0=(E,Z,mu(K0,(Q(1,2),)*2),V0,Z,mu(pl(M0,mu(V0,K0)),(Q(1,2),)*2))
allbox[0,0]=A0
far={}
for line in csv.reader(open('native48_ladder_far_radialcorners.csv')):
 i,j=map(lambda x:int(x)//18,line[:2]);p=parse_pad(line[2:4]);k=parse_pad(line[4:6])
 far[i,j]=(p,Z,Z,k,Z,Z)
P0=mm(far[0,0],allbox[0,0])
Q0=(Z,)*6
for (i,j),A in far.items():
 if i or j:Q0=addm(Q0,mm(A,allbox[j,i]))
# divide power series preserving shared base of corner increment
R=[]
for n in range(6):
 terms=(mu(P0[i],R[n-i]) for i in range(1,n+1) if i//3+(n-i)//3<2 and i%3+(n-i)%3<3)
 R.append(dv(mi(Q0[n],sumI(terms)),P0[0]))
den=pl(E,R[0]);delta_mixed=mu(mi(dv(R[5],den),dv(mu(R[2],R[3]),mu(den,den))),(Q(2),Q(2)))
out=pl(M0,delta_mixed)
assert allbox[1,1][0][0]>0 and out[1]<0
print(json.dumps(dict(projected_corner_modes='l0 radial (0,0) and (1,1) only; far propagated on certified 545-state l0/l1',entries=records,corner_value_relative_increment=pr(R[0]),corner_mixed_log_increment=pr(delta_mixed),selected_corner_mixed_log=pr(out),not_all_545_near_entries=True,scalar_value_00_renorm=True),indent=2))
