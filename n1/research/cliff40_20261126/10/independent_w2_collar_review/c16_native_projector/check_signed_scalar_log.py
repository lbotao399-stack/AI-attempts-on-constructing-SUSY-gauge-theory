from fractions import Fraction as Q
def minus_log(absolute, order):
 d=[Q(x) for x in absolute]
 if len(d)!=order+1 or not d[0]:raise ValueError('UNDEFINED_SIGNED_GERM')
 # g'(t)=−D'(t)/D(t) using ordinary coefficients.
 h=[]
 for k in range(order):
  h.append((-(k+1)*d[k+1]-sum(d[j]*h[k-j] for j in range(1,k+1))) / d[0])
 return h[-1]/order
assert minus_log([3,2,7],2)==Q(-19,9)
# fourth derivative jet from a Gaussian-like output ratio, normalized
# against a signed nonzero -3; global sign drops from log derivative.
assert minus_log([-3,0,6,0,-6],4)==0
assert minus_log([-3,0,6,0,-7],4)==Q(-1,3)
print("ordinary signed jets: quadratic -19/9, quartic 0 versus -1/3; order explicitly not raw derivative")
