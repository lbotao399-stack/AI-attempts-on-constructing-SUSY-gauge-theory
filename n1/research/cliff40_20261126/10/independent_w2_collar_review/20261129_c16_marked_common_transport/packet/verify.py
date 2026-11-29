from fractions import Fraction as F
n=0
for k in range(1,81):
    q=F(1,2**k)
    if not q: raise AssertionError
    # Coefficient over complete two-tag law, f0=1. Derivative from row jet.
    rows=[(1-q,F(0)),(q,2/q)]
    assert sum(w*j for w,j in rows)==2
    for u in range(-50,51):
        t=q*F(u,7)
        h=2*(t/q)/(1+(t/q)**2)
        assert abs(h)<=1 and abs(q*h)<=q
        n+=1
    for c in (-7,0,8):
        B=F(1); N=q*F(1,3)
        Bprime=F(c); Nprime=2+c*N
        cross=(Nprime*B-N*Bprime)/B**2
        assert cross==2
print(n,'exact bounded-point checks; 240 normalization cancellation checks')
