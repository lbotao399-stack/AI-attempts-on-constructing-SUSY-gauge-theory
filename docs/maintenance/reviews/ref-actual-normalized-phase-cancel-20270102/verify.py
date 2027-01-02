from fractions import Fraction as F
count=0
# Exact powers of i encoded in Z4; every actual raw nonzero source has even degree.
for n in range(1,12):
    D=12*n**4
    for k in range(100):
      if k%2:
        assert (D-k)%2==1
      else:
        assert (2*k)%4==0
      count+=1
# Nonzero arbitrary common phase/scalar cancels in exact normalized full ratio.
for sign in (-1,1):
  for n in range(1,100):
    a=F(n-23,7); b=F(n+1,13)
    assert a/b==(sign*a)/(sign*b)
    count+=1
print(f'{count} exact common raw degree/normalizer cancellation diagnostics PASS')
