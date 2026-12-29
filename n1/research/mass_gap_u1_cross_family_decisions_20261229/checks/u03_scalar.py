import random, math
from fractions import Fraction as F
random.seed(7)
# 1. row bounds => |log|det A|| <= (d/2)(|log l|+|log u|), random square A (d x d), Z=AA^T
def mat(n):
    A=[[random.gauss(0,.4)*math.exp(-abs(i-j)) for j in range(n)] for i in range(n)]
    for i in range(n): A[i][i]+=1.6
    return A
def lu(A):
    n=len(A);M=[r[:]+[float(i==j) for j in range(n)] for i,r in enumerate(A)];ld=0
    for i in range(n):
        p=max(range(i,n),key=lambda k:abs(M[k][i]));M[i],M[p]=M[p],M[i];ld+=math.log(abs(M[i][i]));x=M[i][i];M[i]=[v/x for v in M[i]]
        for k in range(n):
            if k!=i:
                f=M[k][i]; M[k]=[a-f*b for a,b in zip(M[k],M[i])]
    return ld,[r[n:] for r in M]
worst=0
for t in range(200):
    d=random.choice([6,12,18]);A=mat(d);Z=[[sum(a*b for a,b in zip(r,s)) for s in A] for r in A]
    lz,Zi=lu(Z);la,_=lu(A);u=max(sum(map(abs,r)) for r in Z);l=1/max(sum(map(abs,r)) for r in Zi)
    assert abs(lz-2*la)<1e-8; rhs=d/2*(abs(math.log(l))+abs(math.log(u))); worst=max(worst,abs(la)/rhs); assert abs(la)<=rhs
print('200 random |log det A| <= d/2(|log l|+|log u|), worst ratio',round(worst,4))
# 2. rectangular count and why 12V fails
for L in (3,9):
    V=1; print('L',L,'target 6(L^4+1)V =',6*(L**4+1)*V,'vs old 12V =',12*V)
# explicit counterexample to a d=12V bound: A = e * I on 6(L^4+1) dims
L=3;d=6*(L**4+1);lam=d*1.0; print('A=e*I: log lam',lam,'bound d=6(L^4+1):',d/2*2*2,'bound d=12V:',12/2*2*2)
# 3. variable ratio short-cost sum
worst=0
for t in range(2000):
    Lmin=random.choice([3,5]);n=random.randint(1,14);V=[F(1)];w=[1.0]
    for _ in range(n): V.append(V[-1]*F(random.choice([Lmin,Lmin*3,Lmin*9]))**4); w.append(w[-1]*random.uniform(.2,1))
    s=sum(w[l]*float(V[l]/V[n]) for l in range(n)); b=w[0]/(Lmin**4-1); worst=max(worst,s/b); assert s<=b*(1+1e-12)
print('2000 random variable-L sums sum w_l V_l <= w_i V_s/(Lmin^4-1), worst ratio',worst)
# 4. entropy
for L in (3,9,27): assert F(6)-F(3,2)*(3*L**4+1)==-F(9,2)*(L**4-1)
print('entropy coefficient 6-(3/2)(3L^4+1) = -(9/2)(L^4-1) ok')
# 5. full scalar growth with increasing per-step cost
worst=0
for t in range(500):
    x=[random.uniform(1e3,1e6)];V=[1.0];n=random.randint(1,12)
    for _ in range(n): L=random.choice([3,9]);x.append(x[-1]+.5*math.log(L));V.append(V[-1]*L**4)
    c=lambda y:(1+math.log(math.log(y)))**.1
    s=sum(c(x[l+1])*(1+math.log(x[l+1]))*V[l] for l in range(n))/V[n]; b=(1+math.log(x[n]))*c(x[n])/(3**4-1); worst=max(worst,s/b); assert s<=b*(1+1e-12)
print('500 random full-scalar sums, worst ratio',worst)
# 6. w_s decreasing
S=lambda x:math.exp(math.log(math.log(x))**2)
f=lambda x:math.log(math.log(x))**2-math.log(x)
print('log(w) at x=1e2,1e3,1e6,1e12,1e24:',[round(f(10.0**k),3) for k in (2,3,6,12,24)])
prev=None; first=None
for i in range(1,4000):
    y=1.2+i*.05; v=2*0+math.log(y)**2-y
    if prev is not None and v>prev: first=y
    prev=v
print('log w increasing anywhere for log x>1.2? last such log x:',first)
# 7. continuation arithmetic
print('5/4*1/4+1/100=',F(5,16)+F(1,100),'<1/3',F(5,16)+F(1,100)<F(1,3),'; 11/30+1/40=',F(11,30)+F(1,40),'; 5/400+1/100<1/40',F(5,400)+F(1,100)<F(1,40),'; 9/11-3/4=',F(9,11)-F(3,4))
print('mesh sum 1/(1-3^-.5)=',1/(1-3**-.5),'max over n>=3 of (1+log n)/sqrt n=',max((1+math.log(n))/n**.5 for n in range(3,10000)))
# condition (log X)^51 S^-1/2 -> 0 : where does it get small?
for y in (1e2,1e10,1e30,1e45,1e50): print('log x=%g  log[(log X)^51 S^-1/2]=%.1f'%(y,51*math.log(y)-.5*math.log(y)**2))
