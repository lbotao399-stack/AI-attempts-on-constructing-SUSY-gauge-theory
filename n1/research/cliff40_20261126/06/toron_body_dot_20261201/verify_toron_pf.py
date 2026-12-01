"""Modular exact det ratios for literal ratio-3 #253 flat body, N=6, m=1/2592.
Twist +/- uses thermal seam at a centered-cell boundary, no source deleted.
"""
from itertools import product

def calc(P,N=6,L=3):
    assert (P-1)%(2*N)==0 and (P-1)%4==0
    g=next(g for g in range(2,P) if pow(g,(P-1)//2,P)!=1 and pow(g,(P-1)//3,P)!=1)
    z=pow(g,(P-1)//(2*N),P); ii=pow(g,(P-1)//4,P)
    assert pow(z,N,P)==P-1 and ii*ii%P==P-1
    v2=pow(2,-1,P); vi=pow(ii,-1,P)
    cos = [(pow(z,k,P)+pow(z,-k,P))*v2%P for k in range(2*N)]
    sin = [(pow(z,k,P)-pow(z,-k,P))*v2*vi%P for k in range(2*N)]
    outputs=[]
    for thermal in [0,1]:
        det=1
        ctr=0
        for q in product(range(N//L),repeat=4):
            detD=1; cc=[0]*5
            for j in product(range(L),repeat=4):
                k=[2*(qi+(N//L)*ji)+(thermal if u==0 else 0) for u,(qi,ji) in enumerate(zip(q,j))]
                a=(4+pow(2592,-1,P)-sum(cos[ki] for ki in k))%P
                b=[sin[ki] for ki in k]
                w=1
                for ki in k:w=w*(1+2*cos[ki])**2*pow(L,-2,P)%P
                norm=(a*a+sum(t*t for t in b))%P
                d=pow(norm,-1,P)
                detD=detD*norm*norm%P
                cc=[(ci+w*d*ai)%P for ci,ai in zip(cc,[a,*b])]
                ctr+=1
            detS=((1+cc[0])**2+sum(t*t for t in cc[1:]))%P
            det=det*detD*detS*detS%P
        assert ctr==N**4
        outputs.append(det)
    periodic, antiperiodic=outputs
    return periodic,antiperiodic,periodic*pow(antiperiodic,-1,P)%P

if __name__=='__main__':
    for P in (1201,2089,4297,87481):
        try:
            a,b,r=calc(P)
        except ValueError:
            continue # a removable intermediate pole, prime is not usable
        print(P,a,b,r)
        assert r!=1

