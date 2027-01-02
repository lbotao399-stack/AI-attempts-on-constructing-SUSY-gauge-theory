"""Exact changed-mask return to original T_s; no division by vacuum."""
import sympy as S
from itertools import product
exec(open('verify_outgoing_car.py').read().split('checks=0')[0])
checks=0
for case in range(4):
    d,m=4,2;f=rng.sample(range(d),m);D=[i for i in range(d) if i not in f]
    s=sum(1<<i for i in D if rng.choice([0,1]));A=unimod(d);B=A.inv().T
    Z=unimod(m);Zi=Z.inv();c=S.Rational(case%2,3);z=S.Rational(case+1,2)
    Gamma=S.diag(*[(-1)**len(occ(t,m)) for t in range(2**m)])
    coat=S.zeros(d,m)
    for i,k in enumerate(f):coat[k,i]=1
    TA=quant(A);TZ=quant(Z)
    def T(mask):return z*TZ*c*hoist(d,f,mask).T*TA
    for k in range(4):
        for ww in product([(j,b) for j in D for b in [0,1]],repeat=k):
            mask=s;sign=1;pull=S.eye(2**d)
            for j,b in ww:
                u=S.eye(d)[:,j];pull=pull*(create(B.T*u) if b else remove(A.T*u))
                if sign==0:continue
                if (mask>>j&1)!=b:sign=0;continue
                sign*=(-1)**len([i for i in occ(mask,d) if i<j]);mask^=1<<j
            if not sign:
                assert T(s)*pull==S.zeros(2**m,2**d)
            else:
                assert Gamma**k*T(mask)==sign*T(s)*pull
                for i in range(m):
                    for b in [0,1]:
                        v=S.eye(m)[:,i]
                        L=create(Z*v) if b else remove(Zi.T*v)
                        pullL=create(B.T*coat*v) if b else remove(A.T*coat*v)
                        assert L*Gamma**k*T(mask)==sign*T(s)*pullL*pull;checks+=1
            checks+=1
print(f'PASS {checks} exact full-matrix changed-mask scalar receiver identities (stronger all-state equality).')
