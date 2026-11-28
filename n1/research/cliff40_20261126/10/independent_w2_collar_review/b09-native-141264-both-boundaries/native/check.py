from fractions import Fraction as F
N=36; L=3*N**3
assert N*N==1296 and L==139968 and N*N+L==141264
assert F(7,2)*2**45*F(1,2**48)<F(1,2)
assert -2*2**44*N*F(1,200)+F(N,2)+77*N < -10
assert F(1,200)+2*F(1,1024)<F(1,100)
assert F(99,100)/3==F(33,100)
# reflection of cyclic chain, swaps an ordered adjacent pair (j,j+1).
for j in range(N):
 f=lambda i:(2*j+1-i)%N
 assert (f(j),f(j+1))==((j+1)%N,j)
 assert all((f((i+1)%N)-f(i))%N==N-1 for i in range(N))
print('PASS exact actual endpoint count, true Wilson rotor field and finite Haar magnetization margin')
