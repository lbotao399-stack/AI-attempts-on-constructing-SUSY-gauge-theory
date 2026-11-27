from fractions import Fraction as F
from itertools import permutations
import json,math
def I(l=0,h=None):return (F(l),F(l if h is None else h))
def ia(a,b):return (a[0]+b[0],a[1]+b[1])
def inn(a):return (-a[1],-a[0])
def im(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)
def iq(a):
    v=[x*x for x in a];return (0 if a[0]<=0<=a[1] else min(v),max(v))
def iv(a):
    if a[0]<=0<=a[1]:raise ZeroDivisionError('uncertified interval pivot')
    return (1/a[1],1/a[0])
Z=(I(),I()); ONE=(I(1),I())
def box(x=0,y=0):return (x if isinstance(x,tuple) else I(x), y if isinstance(y,tuple) else I(y))
def ca(x,y):return ia(x[0],y[0]),ia(x[1],y[1])
def neg(x):return inn(x[0]),inn(x[1])
def sub(x,y):return ca(x,neg(y))
def mul(x,y):return ia(im(x[0],y[0]),inn(im(x[1],y[1]))),ia(im(x[0],y[1]),im(x[1],y[0]))
def div(x,y):
    s=iv(ia(iq(y[0]),iq(y[1]))); z=mul(x,(y[0],inn(y[1])))
    return im(z[0],s),im(z[1],s)
def scale(x,s):return mul(x,box(s))
def asum(x):return sum(max(abs(y[0]),abs(y[1])) for y in x)
def tr(a):return list(map(list,zip(*a)))
def mm(a,b):
    return [[sumc(mul(x,y) for x,y in zip(r,c)) for c in tr(b)] for r in a]
def sumc(g):
    o=Z
    for i in g:o=ca(o,i)
    return o
def norm(a):return max((sum(map(asum,r)) for r in a),default=0)
def ident(n):return [[ONE if i==j else Z for j in range(n)] for i in range(n)]
def inv(a):
    n=len(a); A=[list(a[i])+ident(n)[i] for i in range(n)]
    for k in range(n):
        p=next((j for j in range(k,n) if any(not (x[0]<=0<=x[1]) for x in A[j][k])),None)
        if p is None:raise ZeroDivisionError()
        A[k],A[p]=A[p],A[k]; d=A[k][k]
        A[k]=[div(x,d) for x in A[k]]
        for i in range(n):
            if i!=k:
                d=A[i][k];A[i]=[sub(x,mul(d,y)) for x,y in zip(A[i],A[k])]
    return [r[n:] for r in A]
def pf(A):
    n=len(A); A=[r[:] for r in A]; prod=ONE
    for k in range(0,n,2):
        pairs=[(i,j) for i in range(k,n) for j in range(i+1,n)
            if any(not (x[0]<=0<=x[1]) for x in A[i][j])]
        if not pairs:raise ZeroDivisionError('no excluding-zero skew pivot')
        i,j=max(pairs,key=lambda ij:asum(A[ij[0]][ij[1]]))
        for x,y in ((i,k),(j,k+1)):
            if x!=y:
                A[x],A[y]=A[y],A[x]
                for row in A:row[x],row[y]=row[y],row[x]
                prod=neg(prod)
        v=A[k][k+1]; prod=mul(prod,v)
        for i in range(k+2,n):
            for j in range(i+1,n):
                a=sub(mul(A[k+1][i],A[k][j]),mul(A[k][i],A[k+1][j]))
                A[i][j]=ca(A[i][j],div(a,v)); A[j][i]=neg(A[i][j])
    return prod
def gate(M,order,cols,orient=ONE,Y=None,inverse_cap=1000,real_proof=False):
    if any(a!=b for a,b in orient) or sum(a*a for a,b in orient)!=1:raise ValueError('need exact unit orientation')
    n=len(M); k=n-2
    m=max(map(asum,(x for r in M for x in r)))
    generic=m**(n//2-1)*math.prod(range(1,n-2,2))
    fallback=dict(status='BOUNDED_UNKNOWN',bound=generic,phase_sign=None,method='matching_bound')
    T=[[M[i][j] for j in order] for i in order]
    A=[r[:k] for r in T[:k]];B=[r[k:] for r in T[:k]]
    try:
        if Y is None:Y=inv([[tuple(I((r[0]+r[1])/2) for r in x) for x in rr] for rr in A])
        defect=norm([[sub(x,y) for x,y in zip(r,s)] for r,s in zip(ident(k),mm(A,Y))])
        if defect>=1:return fallback
        ainv=norm(Y)/(1-defect)
        # Bound whole inverse around controller, same row-sum majorant per entry.
        d=ainv*defect
        V=[[tuple(ia(z,I(-d,d)) for z in x) for x in rr] for rr in Y]
        X=[[neg(x) for x in r] for r in mm(V,B)]+ident(2)
        e=sub(T[k][k+1],mm(tr(B),X[:k])[0][1])
        pfa=scale(pf(A),(-1)**sum(a>b for i,a in enumerate(order) for b in order[i+1:]))
    except ZeroDivisionError:return fallback
    signed=mul(orient,mul(pfa,e))
    real_signed=signed[1]==I() or (real_proof and signed[1][0]<=0<=signed[1][1])
    sign=(1 if signed[0][0]>0 else -1 if signed[0][1]<0 else None) if real_signed else None
    lower=max((min(abs(a),abs(b)) if a*b>0 else 0 for a,b in e))
    full_inv=ainv+norm(X)*norm(tr(X))/lower if lower else None
    iszero=e==Z
    out='CERTIFIED_CORANK2' if iszero else 'SAFE_REGULAR' if sign is not None and full_inv is not None and full_inv<=inverse_cap else 'BOUNDED_UNKNOWN'
    ci=[order.index(c) for c in cols]
    mat=mm(mm(X,[[Z,box(-1)],[ONE,Z]]),tr([X[i] for i in ci]))
    for i in range(k):
        for j,c in enumerate(ci):
            if c<k:mat[i][j]=ca(mat[i][j],mul(e,V[i][c]))
    invorder=[order.index(i) for i in range(n)]
    coef=[[mul(mul(orient,pfa),x) for x in mat[i]] for i in invorder]
    return dict(status=out,phase_sign=sign,bound=min(generic,max(asum(x) for r in coef for x in r)),
        method='border_interval',tail=e,coef=coef,residual=defect,A_inv_bound=ainv,inverse_bound=full_inv)
def mat(p,t):
    n=4
    A=[[Z for i in range(n)] for j in range(n)]
    for i,j,v in [(0,1,p),(0,2,box(1)),(1,3,box(1)),(2,3,t)]:
        A[i][j]=v;A[j][i]=neg(v)
    return A
def run():
    # Real skew nonzero B; e=t−1/2, Pf=2t−1. Test both orientations.
    good=gate(mat(box(2),box(I(F(3,4),1))),[1,0,2,3],[0,3])
    zero=gate(mat(box(2),box(F(1,2))),[1,0,2,3],[0,3])
    near=gate(mat(box(2),box(I(F(49,100),F(51,100)))),[1,0,2,3],[0,3])
    untrusted=gate(mat(box(I(-1,2)),box(1)),[0,1,2,3],[0],Y=ident(2))
    # Truly complex B/A, with fixed physical orientation i: Pf=-i×positive.
    nonzero_defect=gate(mat(box(I(F(199,100),F(201,100))),box(I(F(3,4),1))),[0,1,2,3],[0,3],real_proof=True)
    thin=gate(mat(box(2),box(F(1,2)+F(1,10**7))),[0,1,2,3],[0,3]); assert thin['status']=='BOUNDED_UNKNOWN' and thin['phase_sign']==1
    assert nonzero_defect['status']=='SAFE_REGULAR' and 0<nonzero_defect['residual']<1
    C=[[Z,box(0,-2),Z,Z],[box(0,2),Z,Z,Z],[Z,Z,Z,ONE],[Z,Z,box(-1),Z]]
    cx=gate(C,[0,1,2,3],[0,3],orient=box(0,1))
    assert (good['status'],good['phase_sign'])==('SAFE_REGULAR',1)
    assert zero['status']=='CERTIFIED_CORANK2' and zero['coef'][2][1]==box(-2)
    assert near['status']=='BOUNDED_UNKNOWN' and near['method']=='border_interval' and near['bound']>=2
    assert untrusted['status']=='BOUNDED_UNKNOWN' and untrusted['method']=='matching_bound' and untrusted['bound']==2
    assert (cx['status'],cx['phase_sign'])==('SAFE_REGULAR',1)
    # Independently exact regular samples from inside the same interval must stay enclosed.
    for z in (F(49,100),F(1,2),F(51,100)):
        exact=gate(mat(box(2),box(z)),[0,1,2,3],[0,3])
        for a,b in zip(exact['coef'],near['coef']):
            for c,d in zip(a,b):
                assert all(dj[0]<=cj[0]<=cj[1]<=dj[1] for cj,dj in zip(c,d))
    print(json.dumps({name:{k:v for k,v in obj.items() if k!='coef'} for name,obj in
        [('safe',good),('zero',zero),('unknown_tail',near),('unknown_chart',untrusted),('complex_orientation',cx),('nontrivial_residual',nonzero_defect),('positive_but_illconditioned',thin)]},default=str,indent=2))
if __name__=='__main__':run()

