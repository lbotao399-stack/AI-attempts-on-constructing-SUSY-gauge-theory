from fractions import Fraction as F
g=F(4726,10000);r=F(61,10000)
A=(1+2/g)**4
B=(1+(2+2*F(139,1000))*r/g)**16
assert A<750 and B<F(159,100)
obs=256
assert 1/(A*A*obs)>F(69,10**10)
assert 1/(B*B*obs)>F(15,10000)
# ln10>2.3, so exp(-96)>10^-42 (strict, 2.3*42=96.6).
# Bound exp(2.3)<10 by positive Taylor+tail, without numeric logs.
def ex_upper(x,n=50):
  p=s=F(1)
  for i in range(1,n+1):p*=x/i;s+=p
  return s+p*x/(n+1)/(1-x/(n+2))
assert ex_upper(F(23,10))<10
assert A*F(1013,1000)<1000
assert B*F(1013,1000)*ex_upper(48*r)<3
# per full intercell lower > 10^-45; each capped >1/3>1/10.
assert 1728*45+2176==79936
cR=F(2,49)+F(5000,4851)
cM=F(99,49)+F(2500,4851)
cG=cR+2*F(1001,1000)*cM
assert cG< F(616,100)
err=F(16,10**8)
assert cG*err+(cM*err)**2<F(1,10**6)
D=F(1,4)+F(1456,1000)**2/2592
width=3*D
assert width<F(753,1000)
# Worst-case Hoeffding n >= W^2 log(2/.01)/(2*(1e-6)^2), using log 200<5.3.
n_IID_pairs=F(753,1000)**2*F(53,10)/(2*F(1,10**6)**2)
assert n_IID_pairs<F(151,10)*10**11
print(f"Pf conditional ratio guards intercell={float(A):.12g}, capped interior={float(B):.12g}")
print("positive sweep minorization >10^-79936 is a proof only, not a useful mixing budget")
print(f"common-ratio error at epsilon=1.6e-7 <1e-6; first-order coefficient {float(cG):.12g}")
print("paired global range <.753; generic 99% Hoeffding 1e-6 statistical radius budgets about 1.5e12 IID pairs")

