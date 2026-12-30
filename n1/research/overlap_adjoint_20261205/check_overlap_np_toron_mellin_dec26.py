#!/usr/bin/env python3
"""Exact Mellin pole model, not an interacting gauge integral."""
import mpmath as mp
mp.mp.dps=70
def integral(a,b,beta):
    if a==b:
        return -mp.diff(lambda s: beta**(-s)*mp.gammainc(s,0,beta),a)/8
    return (beta**(-b)*mp.gammainc(b,0,beta)-beta**(-a)*mp.gammainc(a,0,beta))/(8*(a-b))
def asym(a,b,beta):
    if a==b:
        return beta**(-a)*mp.gamma(a)*(mp.log(beta)-mp.digamma(a))/8
    return (beta**(-b)*mp.gamma(b)-beta**(-a)*mp.gamma(a))/(8*(a-b))
for m,n in [(0,0),(1,0),(1,1),(2,1),(4,2),(3,0)]:
    a=mp.mpf(3)+mp.mpf(m)/2;b=mp.mpf(3+n)
    beta=mp.mpf(150)
    actual=integral(a,b,beta)
    approx=asym(a,b,beta)
    direct=mp.quad(lambda u: u**(a-b-1)*mp.gammainc(b,0,beta*u)/beta**b/8,[0,1/beta,1])
    assert abs(actual-direct)<mp.mpf('1e-60')
    assert abs(actual-approx)<mp.mpf('1e-60')
    print(m,n, 'powers', str(a),str(b),'log',a==b,'relerr',mp.nstr(abs(actual-direct)/abs(actual),5))
print('PASS: exact monomial double Mellin model; no actual gauge coefficient tested')
