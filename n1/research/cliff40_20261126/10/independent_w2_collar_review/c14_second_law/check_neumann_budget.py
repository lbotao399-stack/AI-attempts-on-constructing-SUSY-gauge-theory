from fractions import Fraction as F
q=F(15552,20735)
b=1-q
k=q/6
ed=8*k
s=b/(b+ed)
# rank 48 over 3 relative rows, at most 1e-6 error total:
# 24 * -log(1-tau) <= 24*tau/(1-tau) <= 1/(3e6)
tau=F(1,72000001)
def safe(n):
    x=ed*q**(n+1)/b
    return x<s and x/(s-x)<=tau
n=next(i for i in range(100) if safe(i))
assert n==73 and not safe(n-1)
print('degree',n,'terms',n+1,'exact Woodbury singular floor',s)
