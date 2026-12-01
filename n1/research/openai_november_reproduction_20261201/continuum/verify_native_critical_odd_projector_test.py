"""Exact two-arc and parity projector algebra, not a measured interacting spectrum."""
from fractions import Fraction as Q
from itertools import product
import sympy as S
N=48
t=N//3
s0=9
h=1
Dg=1
b=Q(21,20)
assert s0-2*(Dg+h)>=4 and s0+2*(Dg+h)<t
Xp=[Q(1),Q(24,25),Q(3,5),Q(7,12)]
par=[+1,-1,+1,-1]
mom=[0,0,0,0]
pairs=[(r,s) for r,s in product(range(4),repeat=2) if par[r]!=par[s] and mom[r]==mom[s]]
z=[Xp[r]/Xp[s] for r,s in pairs]
Z=sum(u**N for u in Xp)
zt=lambda u,n:[Xp[r]**(N-n-2)*Xp[s]**(n-2)/(N**3*Z) for r,s in pairs]
low=[1/b<=x<=b for x in z]
den=(b**h-b**(-h))**2/4
def W(w,x,y):
    return sum(a*b*c for a,b,c in zip(w,x,y))
def positive(x):
    return S.simplify(x).is_nonnegative
cnt=0
for rnd in range(1,5):
    U=[Q(3+r+2*s,rnd+9) for r,s in pairs]
    V=[v*(Q(1) if p else Q(1,10**6)) for v,p in zip(U,low)]
    for ps in [-1,+1,None]:
        sign=lambda r: par[r] if ps is None else int(par[r]==ps)
        flags=[1 if ps is None else sign(r) for r,_ in pairs]
        weights=lambda n:[a*b for a,b in zip(zt(None,n),flags)]
        G=lambda n,u,v:W(weights(n),u,v)
        ws=weights(s0)
        # Project incoming parity, keeping AP partition for the parity-inserted trace.
        if ps:
            ap=W(zt(None,s0),U,V)
            per=W(zt(None,s0),[par[r]*u for (r,_),u in zip(pairs,U)],V)
            assert G(s0,U,V)==(ap+ps*per)/2
        marked_diff=[(Xp[r]**(2*h)-Xp[s]**(2*h))*v/2 for (r,s),v in zip(pairs,V)]
        greater_amp_weight=[w/(Xp[r]*Xp[s])**(2*h) for (r,s),w in zip(pairs,ws)]
        dq=(G(s0-2*h,V,V)+G(s0+2*h,V,V)-2*G(s0,V,V))/4
        assert dq==W(greater_amp_weight,marked_diff,marked_diff)
        tail=W([u*(not p) for u,p in zip(ws,low)],V,V)
        assert tail<=dq/den
        gu=G(s0,U,U);gv=G(s0,V,V);mixed=G(s0,V,U)
        pu=W([u*p for u,p in zip(ws,low)],U,U)
        rho=S.sqrt(S.Rational(mixed*mixed/(gu*gv)))
        eta=S.sqrt(S.Rational(dq/(den*gv)))
        assert positive(rho-eta)
        lb=rho*S.sqrt(1-eta**2)-eta*S.sqrt(1-rho**2)
        assert positive(S.Rational(pu/gu)-lb**2)
        pt=W([u*p for u,p in zip(weights(t),low)],U,U)
        assert pt>=b**(-(t-s0))*pu
        labs=sum(W(ws,[(1-Xp[r]**h)*v for r,v in zip(leg,V)],[(1-Xp[r]**h)*v for r,v in zip(leg,V)]) for leg in zip(*pairs))
        ab=[low[i] and Xp[r]>=1/b and Xp[s]>=1/b for i,(r,s) in enumerate(pairs)]
        lost=W([u*(not p) for u,p in zip(ws,ab)],V,V)
        assert lost<=dq/den+labs/(1-b**(-h))**2

        for p in ([Q(1,7),Q(3,10),Q(11,20)],[Q(0),Q(1),Q(0)]):
            mon=range(-Dg,Dg+1)
            polynomial=lambda zi:sum(u*zi**k for k,u in zip(mon,p))
            Mbound=sum(abs(u)*b**abs(k) for k,u in zip(mon,p))**2
            moment=lambda j:G(s0-j,U,U)
            lp=sum(c*d*(moment(k+l)-(moment(k+l+2*h)+moment(k+l-2*h)-2*moment(k+l))/(4*den))
                for k,c in zip(mon,p) for l,d in zip(mon,p))
            assert lp==sum(weight*u*u*polynomial(zi)**2*(1-(zi**h-zi**(-h))**2/(4*den)) for weight,u,zi in zip(ws,U,z))
            assert max(lp,0)/Mbound<=pu
        cnt+=1
print(f'{cnt} exact ordered two-arc parity/defect/angle/absolute-cuts controls; {2*cnt} true-time Laurent moment inequalities')
for width in [2,4,6]:
    k=(width-2)//2
    for r,s in pairs:
        lr,ls=Xp[r],Xp[s]
        pad=(lr*ls)**k
        assert lr**(N-s0-width)*ls**(s0-width)*pad**2==lr**(N-s0-2)*ls**(s0-2)
        deriv=(lr**(2*h)-ls**(2*h))/2
        assert lr**(N-s0-width-2*h)*ls**(s0-width-2*h)*(pad*deriv)**2==lr**(N-s0-2)*ls**(s0-2)*((lr/ls)**h-(ls/lr)**h)**2/4
print('exact common symmetric padding and derivative compensations for 3 original-support widths')
