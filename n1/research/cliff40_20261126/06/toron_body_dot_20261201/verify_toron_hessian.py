"""Exact modular Hermitian determinant jets on the original #253 F=0 body."""
from itertools import product
from verify_toron_pf import calc

def compute(P,N=6):
    L=3
    def inv(a): return pow(a,-1,P)
    def c(a):return (a%P,0,0)
    def add(a,b):return tuple((x+y)%P for x,y in zip(a,b))
    def sm(a,k):return tuple(x*k%P for x in a)
    def mul(a,b):return tuple(sum(a[j]*b[k-j] for j in range(k+1))%P for k in range(3))
    def iv(a):
        i=inv(a[0]);return i,-a[1]*i*i%P,(a[1]*a[1]*i**3-a[2]*i*i)%P
    def sq(a):return mul(a,a)
    def asum(xs):
        a=c(0)
        for x in xs: a=add(a,x)
        return a
    g=next(g for g in range(2,P) if pow(g,(P-1)//2,P)!=1 and pow(g,(P-1)//3,P)!=1)
    z=pow(g,(P-1)//(2*N),P); ii=pow(g,(P-1)//4,P)
    assert pow(z,N,P)==P-1 and ii*ii%P==P-1
    cos = [(pow(z,k,P)+pow(z,-k,P))*inv(2)%P for k in range(2*N)]
    sin = [(pow(z,k,P)-pow(z,-k,P))*inv(2*ii)%P for k in range(2*N)]
    out=[]
    for thermal in [0,1]:
        det = c(1)
        for q in product(range(N//L),repeat=4):
            cc=[c(0)]*5
            for j in product(range(L),repeat=4):
                k=[2*(qi+(N//L)*ji)+(thermal if u==0 else 0) for u,(qi,ji) in enumerate(zip(q,j))]
                cs=[(cos[ki],-sin[ki],-cos[ki]*inv(2)) if u==0 else c(cos[ki]) for u,ki in enumerate(k)]
                sn=[(sin[ki],cos[ki],-sin[ki]*inv(2)) if u==0 else c(sin[ki]) for u,ki in enumerate(k)]
                a=add(c(4+inv(2592)),sm(asum(cs),-1))
                w=c(1)
                for co in cs:w=mul(w,sm(sq(add(c(1),sm(co,2))),inv(9)))
                norm=asum([sq(a),*(sq(t) for t in sn)])
                det=mul(det,sq(norm))
                cc=[add(ci,mul(mul(w,iv(norm)),ai)) for ci,ai in zip(cc,[a,*sn])]
            det=mul(det,sq(asum([sq(add(c(1),cc[0])),*(sq(t) for t in cc[1:])])))
        assert det[1]==0 and det[0] 
        out.append((det[0],2*det[2]*inv(det[0])%P))
    return out

if __name__=='__main__':
    for P in (1201,2089,4297,87481):
        a,b,r=calc(P)
        (p,dp),(a0,da)=compute(P)
        assert p==a and a0==b and dp and da and (dp-da)%P
        print(P, 'periodic',p,dp,'antiperiodic',a0,da, 'ratio',r)

