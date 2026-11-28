from fractions import Fraction as Q
from itertools import product
b3=Q(2,2**3*24*105)
a=[Q('.043356'),Q('.0009452'),b3]
b=[Q('.070557'),Q('.002139'),b3]
p=[Q('.314'),Q('.072'),Q('.0101')]
ak=[Q('.600'),Q('.0143'),(16+6)*b3*2]
bk=[Q('.484'),Q('.0183'),(16+6)*b3*2]
pk=[Q(5)*p[0],Q(6)*p[1],Q(7)*p[2]]
deg=[3,5,14]
def U(x):return x,0
def ad(a,b):return a[0]+b[0],a[1]+b[1]
def md(a,b):return a[0]*b[0],a[0]*b[1]+a[1]*b[0]
def dv(a,b):return a[0]/b[0],(a[1]*b[0]+a[0]*b[1])/b[0]**2
def prod(q):
 t=U(Q(1))
 for x in q:t=md(t,x)
 return t
def summ(x):
 t=U(Q(0))
 for w in x:t=ad(t,w)
 return t
a=list(zip(a,ak));b=list(zip(b,bk));p=list(zip(p,pk))
S=[prod([a[i]]*2+[p[i]]*2) for i in range(3)]
Ss=summ(md(U(w),t) for w,t in zip(deg,S))
W=[prod([U(deg[i]),p[i],p[i]]) for i in range(3)];Wtot=summ(W)
L=summ(prod([U(deg[i])]+[a[i]]*4+[b[i]]*2+[p[i]]*2) for i in range(3))
SS=md(Ss,Ss)
main=dv(ad(summ(prod([U(2),w,s]) for w,s in zip(W,S)),md(Wtot,SS)),(1-SS[0],SS[1]))
# Pure scalar conditional measure of long A2/A3 path reintroduced; 96
# conservative intrinsic k-score reserve on the short-arm angular expectation.
C=(2*L[0]/(1-L[0]),2*(L[1]+96*L[0])*(1+L[0])/(1-L[0])**2)
out=ad(main,md(C,Wtot))
print('native t1/t2 two clean arcs',list(map(float,Ss)),'outer physical path',list(map(float,L)))
print('pure scalar q90 primitive-pair rho,d_k rho',list(map(float,out)))
print('rough raw S,T budget at E=1216,Smax=14,source k intrinsic400',float(14*out[0]),float((1216*14+400)*out[0]+14*out[1]))
assert out[0]<Q('1.102e-4') and out[1]<Q('.0054')

# Native conditional old ring ports at fixed true A2,A3. Exactly two h6+
# primitive short arms per t_i; no marked insertion at a midpoint.
def mono(A,B,P):
 return summ(prod([U(deg[i])]+[a[i]]*A+[b[i]]*B+[p[i]]*P) for i in range(3))
P=mono(0,0,1); R=mono(1,0,1); RP=mono(1,0,2);RR=md(R,R)
ut=dv(ad(md(U(2),RP),md(P,RR)),(1-RR[0],RR[1]))
uv=mono(1,1,0);ud=mono(2,0,0);uvB=mono(1,1,1)
# Pure v/B port: short outer A2/B and A3/B paths h2,h6^2,primitive.
RB=mono(2,1,1);RB2=md(RB,RB)
densB=dv(ad(md(U(2),RB),RB2),(1-RB2[0],RB2[1]))
# Pure geometry t1/B and t2/B pairs can use near B conditional norm.
pairv=md(mono(1,1,2),densB)
triv=prod([ut,ut,uvB,densB])
pure=ad(out,ad(md(U(2),pairv),triv))
# For arbitrary mixed old subsets t_i still conditionally integrable; v and z
# may share active angular perturbations, so do not use further attenuation.
qall=summ(prod(Qq[i] for i in S) for Qq in [[ut,ut,uv,ud]] for k in range(2,5) for S in __import__('itertools').combinations(range(4),k))
# Old q89 true even star, crude dirty-stem bound allows single primitive z limb.
oldP=mono(1,0,1);oldT=P
oldTri=ad(md(U(2),prod([oldP,(oldP[0]-a[0][0]*3*p[0][0],oldP[1]-3*md(a[0],p[0])[1]),oldT])),
          prod([oldP,oldP,(oldT[0]-3*p[0][0],oldT[1]-3*p[0][1])]))
oldQ=ad(mono(2,0,2),ad(md(U(2),mono(1,0,2)),oldTri))
old=[mono(2,0,0),mono(2,0,0),mono(1,1,0),mono(1,1,0),mono(1,1,0),oldQ]
ov=prod((1+c,d) for c,d in old);ov=(ov[0]-1,ov[1])
mixed=md(qall,ov)
t,tk=ad(pure,mixed)
# source cross conservatively keeps all q90 subsets and all older products
mu=2*a[0][0]**3+a[0][0]
gs=md(U(mu/3),md(qall,(1+ov[0],ov[1])))
print('q90 conditionally transmitted t_i sup,k',list(map(float,ut)))
print('pure scalar all q90 groups',list(map(float,pure)),'mixed bound',list(map(float,mixed)),'new full scalar',float(t),float(tk))
print('cross source q90 additional',list(map(float,gs)))
# Explicit sufficient gate for radial evidence. Includes legacy old angular
# terms in same k/ss normalization and original 4+4 shell after q90.
t+=Q('5.59505e-7');tk+=Q('0.000112650')
g=gs[0]+Q('3.626803e-5');gk=gs[1]+Q('.002019690')
E=1216;Smax=14;sep=400
errs=[t,E*t+tk,Smax*t+g,(E*Smax+sep)*t+Smax*tk+(E+500)*g+gk]
print('conditional whole raw angular fixed reference envelopes',list(map(float,errs)))

d0=Q('2.090031e-8');d1=Q('.000226243')
x0,xK,xS,xT=errs
a0=1+x0
x0+=a0*d0
xK+=a0*(E*d0+d1)
xS+=a0*Smax*d0
xT+=a0*((E*Smax+sep)*d0+Smax*d1)
# Purely conditional: these score caps must be proved on actual q90 radial bank,
# not taken from 89. Centered S means Wss/W+7, centered K uses 1144.
Ks,Ss,Ts=Q(650),Q('0.4'),Q(280)
dK=(xK+Ks*x0)/(1-x0); dS=(xS+Ss*x0)/(1-x0); dT=(xT+Ts*x0)/(1-x0)
allow=dT+Ks*dS+(Ss+dS)*dK
print('full physical outside-radial envelope incl original coupled 4+4 shell',
      list(map(float,(x0,xK,xS,xT))))
print('conditional sufficient negative margin at score caps |K|650, |S|.4, |T|280:',float(allow))
assert allow<Q('6.7')
