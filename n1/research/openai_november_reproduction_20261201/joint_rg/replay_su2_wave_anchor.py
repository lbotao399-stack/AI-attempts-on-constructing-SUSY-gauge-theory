"""Exact finite-field reductions of actual composed AP axial Schur symbols."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

def root(order):
    prime=lambda n: n>1 and all(n%q for q in range(2,isqrt(n)+1))
    p=next(order*j+1 for j in range(1,2000) if prime(order*j+1))
    z=next(x for x in range(2,p) if pow(x,order,p)==1 and all(
        pow(x,order//d,p)!=1 for d in (2,3,5,7) if order%d==0))
    return p,z

def replay(L,N):
    order=4*L*N
    p,z=root(order)
    inv=lambda x:pow(int(x)%p,-1,p)
    ii=pow(z,order//4,p)
    qphase=pow(z,2*L,p)
    qinv=inv(qphase)
    cq=(qphase+qinv)*inv(2)%p
    sq=(qphase-qinv)*inv(2*ii)%p
    half=pow(z,L,p)
    u=(half+inv(half))*ii*inv(half-inv(half))%p
    expected_A=(L-4*(L-1)*(L+1+(2*L-1)*u*u)*inv(3*L*(1+u*u)**2))%p
    expected_W=(-(L-1)+2*(L-1)*(L-2)*(1-cq)*inv(6*L))%p
    expected_M=(L-2*(L-1)*(L-2)*(1-cq)*inv(6*L))%p
    coeff={}
    for sign in (-1,1):
        d=0; ds=0; ws=0
        c=(L-1)*inv(2*L)%p
        for j in range(L):
            fp=pow(z,2*(1+2*N*j),p)
            if L<=243:
                w=pow(sum(pow(fp,k,p) for k in range(-(L//2),L//2+1))*inv(L)%p,2,p)
            else:
                hfp=pow(z,1+2*N*j,p)
                w=pow((half-inv(half))*inv(L*(hfp-inv(hfp)))%p,2,p)
            F0=inv(1-pow(fp,-sign,p))
            ws+=w
            d+=w*F0
            ds+=w*F0*F0
        assert ws%p==1
        m0=inv(c+d*inv(L))
        m1=(m0*m0*ds*inv(L))%p
        assert m0==(1-pow(qphase,-sign,p))%p
        coeff[sign]=m1
    da=(coeff[1]+coeff[-1])*inv(2)%p
    dw=(coeff[1]-coeff[-1])*inv(2*ii*sq)%p
    assert da==expected_A and dw==expected_W
    assert (da-(1-cq)*dw)%p==expected_M
    # Direct contact would shift the real covariance except at L=3.
    if L!=3: assert inv(L)!=(L-1)*inv(2*L)%p
    return p

if __name__=='__main__':
    for L,N in product((3,9,27,81,243,3**11), (4,8,16)):
        print(L,N,replay(L,N))
    print("18 exact odd-ratio AP branch pairs through L=3^11: direct Fourier, wave and mass jets")
