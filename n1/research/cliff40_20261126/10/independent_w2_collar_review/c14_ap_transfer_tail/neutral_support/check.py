from collections import Counter
w=Counter({(0,0):1})
for h in (-2,0,2)*2:
    out=w.copy()
    for (k,n),v in w.items():out[k+h,n+1]+=v
    w=out
sing=[w[0,n]-w[2,n] for n in range(7)]
assert sing==[1,0,1,4,1,0,1]
from math import log10
V=216; G=24*V
lb=(4**V+G-1)//G
e1=.8192494103556205; e2=.5903752948221898
assert e1**4<.451<.590<e2
print('singlet multiplicities by number:',sing)
print('lower dimension of even zero-momentum cubic scalar grade-0 sector: >=10^',log10(lb))
print('neutral electric J0 tail = e2; four-edge odd-loop e1^4 ~',e1**4)
