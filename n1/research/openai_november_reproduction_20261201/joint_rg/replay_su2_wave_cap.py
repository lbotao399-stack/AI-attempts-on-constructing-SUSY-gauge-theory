"""Exact rational cap invoices and independent finite Schur check at nonzero m."""
from fractions import Fraction as F
from math import isqrt
from replay_su2_wave_anchor import root

def replay(L,N,d,ms):
    order=4*L*N; p,z=root(order)
    inv=lambda x:pow(int(x)%p,-1,p)
    gamma=8*d*L**4*(L-1)
    lam=ms*inv(gamma)%p
    a=(1+lam)%p
    c=(L-1)*inv(2*L)%p
    qhat=pow(z,2*L,p)
    hq=pow(z,L,p)
    y=pow(a,L,p)
    A=B=0
    # Horner sums avoid explicit large real powers.
    for k in range(L):
        A=(A*a+L-k)%p
        B=(B*a+k)%p
    A=A*inv(L*L)%p; B=B*inv(L*L)%p
    C0=(c*y+A)%p; C1=(B-c)%p
    den=(C0*C0+C1*C1+C0*C1*(qhat+inv(qhat)))%p
    for sign in (-1,1):
        raw=0
        for j in range(L):
            hp=pow(z,1+2*N*j,p)
            fp=hp*hp%p
            w=pow((hq-inv(hq))*inv(L*(hp-inv(hp)))%p,2,p)
            raw+=w*inv(a-pow(fp,-sign,p))
        out=inv(c+raw*inv(L))
        x=pow(qhat,-sign,p)
        assert out==(y-x)*inv(C0+C1*x)%p
    assert den and (A+y*B)%p
    return p

if __name__=='__main__':
    for L,d in ((3,1),(9,2),(27,3),(3**11,11)):
        for ms in (-1,1):
            print(L,ms,replay(L,8,d,ms))
    t=F(1,100)
    assert (4+F(20,3)+F(100,9)*t)/(1-F(10,3)*t)**2 < 16
    U,U1,U2=F(".027"),F("1.40"),F("4.90")
    V,V1,V2=F(".96"),F("1.73"),F("2.78")
    c=U2/V+2*U1*V1/V**2+U*V2/V**2+2*U*V1**2/V**3
    assert c<20 and 1-F(1,24)-F(20,432)>F(9,10)
    assert F(16,432)*F(9,8)==F(1,24)
    print('8 exact nonzero-mass composed AP branch pairs incl. L=3^11; 4 exact cap invoices')
