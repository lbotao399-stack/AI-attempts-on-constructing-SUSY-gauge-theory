from fractions import Fraction as F
N=36;V=N**4;Vs=N**3;s=F(1,2**27);C=160
G=F(N*N,8*V)*sum(F((2*k+1)**4-(2*k-1)**4,k*k) for k in range(1,N//2+1))
assert G*V*s< F(124,1000)**2
assert s*N*N/8 < 1-F(999,1000)**2
assert F(999,1000)-F(124,1000)==F(7,8)
assert F(22,7)/N<F(1,10) and 2-F(1,600)>F(199,100)
def lg(x,n=30):
 r=F(x-1,x+1)
 return 2*sum(r**(2*i+1)/F(2*i+1) for i in range(n))+2*r**(2*n+1)/((2*n+1)*(1-r*r))
assert 96*(lg(2)+lg(3))<173 # 12 beta = 96(ln2+ln3)
assert F(173,3)-F(438,7)==F(-103,21)
t=F(103,21)-4
assert F(27,10)**4*(1+t+t*t/2)>100
assert F(201,200)**2*(1-F(1,C*C))>1 # arcsin h <=1.005 h
assert F(100,99)*245*F(201,100)/F(314,100) < C
m=F(199,100)*F(7,8)**2
r=C*C*N*N*s/m
b=F(22,7)*F(11,4)*r/2
assert b<F(3,4) and F(3,4)**5<F(1,4)
gain=Vs//5
assert gain==9331
print(dict(s='2^-27',Green_diag=float(G),site_norm_floor='7/(8 sqrt(V))',per_line_band_C=C,
 target_moment_mean_threshold=float(r),laplace_bound_squared=float(b),relative_tail='2^-'+str(gain)))
assert b**4<F(1,4) and b**100<F(1,2**51)
assert 51*Vs//200==11897
print('refined dyadic Laplace exponent <2^-11897')
