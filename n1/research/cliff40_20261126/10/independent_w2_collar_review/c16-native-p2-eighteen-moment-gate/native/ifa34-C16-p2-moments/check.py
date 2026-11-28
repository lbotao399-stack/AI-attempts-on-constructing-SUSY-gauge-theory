from fractions import Fraction as Q
from math import factorial as fact,comb
from pathlib import Path
import json
from hashlib import sha256
p=Path('ifa34-C16-p2-radial/receipt.json');R=json.loads(p.read_text())
eps=Q(R['radial_half_width_exact']);u0=Q(R['radial_center']);g0=10+6*u0
M=13;N=4691
# L1 operator envelopes on true primitive reference density jets.
# conditioning on the actual scalar radial preserves these envelopes.
V={'Z':1,'K':N,'S':M,'M':M+2*M*N,'U':M+2*M*M,'T':2*(M+M*N+2*M*M+5*M*M*N)}
mate={'K':'Z','M':'S','T':'U'}
L=Q(15,4)
assert L*eps<1
maxf=1/(1-L*eps)
def rest(d):
 n=d+1
 ef=maxf*L**n*eps**n/fact(n)
 Gmax=g0+6*eps
 Cmax=g0/4+3*eps
 eg=maxf*((Cmax+Gmax/4)*L**n+Q(9,2)*n*L**(n-1))*eps**n/fact(n)
 pads={j:Q(h)*ef+(V[mate[j]]*eg if j in mate else 0)for j,h in V.items()}
 return dict(degree=d,recorded_nonconstant_moments=6*d,normalized_factor_f_pad=str(ef),thermal_centered_g_pad=str(eg),component_raw_pad_exact={j:str(x)for j,x in pads.items()},component_raw_pad_approx={j:float(x)for j,x in pads.items()})
# Directed series at the sole physical anchor, no parameter scan.
def F(j):
 def term(n):return g0**n/Q(4**(n+j)*fact(n)*fact(n+j+1))
 p=sum(term(n)for n in range(41))
 return p,p+2*term(41)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(a,x):return (a[0]*x,a[1]*x)if x>=0 else (a[1]*x,a[0]*x)
def mul(a,b):
 q=[x*y for x in a for y in b];return min(q),max(q)
def div(a,b):
 assert b[0]>0
 return mul(a,(1/b[1],1/b[0]))
def co(i,der):
 t=(Q(0),Q(0))
 for n in range(i+1):t=add(t,scale(F(n+der),comb(i,n)*3**(i-n)*6**n))
 return scale(div(t,F(0)),Q(1,fact(i)))
Z=[co(i,0)for i in range(5)];Z[0]=(Q(1),Q(1))
G=[co(i,1)for i in range(5)]
C=scale(G[0],-2*g0)
D=[(Q(0),Q(0))]
for i in range(1,5):
 D.append(add(add(mul(C,Z[i]),scale(Z[i-1],3)),add(scale(G[i],2*g0),scale(G[i-1],12))))
rr=[rest(d)for d in [2,3,4]]
assert Q(rr[1]['component_raw_pad_exact']['T'])<Q(1,100)
# Finite differences: cubic moments don't determine the answer exactly, even
# with positive support. Difference of two positive probability measures.
lam=[Q((-1)**(4-i)*comb(4,i),8)for i in range(5)]
h=eps/2;u=[u0+(i-2)*h for i in range(5)]
assert all(sum(l*x**n for l,x in zip(lam,u))==0 for n in range(4))
assert sum(x for x in lam if x>0)==1==-sum(x for x in lam if x<0)
assert sum(l*x**4 for l,x in zip(lam,u))==3*h**4
print(json.dumps(dict(architecture='endpoint normalized density jets, single complete old reference',center=str(u0),cap_radial_width=str(eps),true_primitive_source_amp=M,primitive_thermal_amp=N,physical_projected_jet_l1_bounds=V,hypothetical_tape='18 same-law primitive-normalized radial moments (total order 1..3 for each of six slots); none assumed available',directed_coefficients={'f':[[str(z)for z in y]for y in Z],'g':[[str(z)for z in y]for y in D]},rational_uniform_estimates=rr,physical_obstruction='two positive radius distributions have equal cubic moments but different exact f transfer because its fourth u derivative is strictly positive',fourth_moment_gap_exact=str(3*h**4),geometry_sha=sha256(p.read_bytes()).hexdigest()),indent=2))
