from fractions import Fraction as F
for n in (4,8,12,36):
    M=n*n
    def link(x,y,axis):
        return x%n if axis==1 else (-n*(y%n) if x%n==n-1 else 0)
    d=lambda x,y:(link(x,y,0)+link(x+1,y,1)-link(x,y+1,0)-link(x,y,1))%M
    assert all(d(x,y)==1 for x in range(n) for y in range(n))
    s=n//4
    for x0,y0 in ((0,0),(n-1,n-1)):
        loop=sum(link(x0+j,y0,0)-link(x0+j,y0+s,0) for j in range(s))
        loop+=sum(link(x0+s,y0+j,1)-link(x0,y0+j,1) for j in range(s))
        assert F(loop%M,M)==F(1,16)
    print(f'N={n}: every periodic plaquette has phase 1/{M}; adjoint rectangle phase 1/8')
