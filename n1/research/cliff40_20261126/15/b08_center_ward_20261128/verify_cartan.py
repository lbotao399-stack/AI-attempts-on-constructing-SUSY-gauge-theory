"""Independent finite-field and Fourier checks of the original spin readouts."""
from fractions import Fraction
from itertools import product
import numpy as np
from angular_ward import angular_ward

def exact_sector(n,m):
    # Invert a signed cyclic shift column by its actual difference equations.
    a, t = 1 + m, n//3
    plus = [a**(n-u-1)/(1+a**n) for u in range(n)]
    minus = [plus[0]]+[-a**(u-1)/(1+a**n) for u in range(1,n)]
    for i in range(n):
        assert a*plus[i] - (plus[i-1] if i else -plus[-1]) == (i==0)
        assert a*minus[i] - (minus[i+1] if i+1<n else -minus[0]) == (i==0)
    # Exact diagonal spin contractions use gamma_0 = diag(1,1,-1,-1);
    # a magnetic bivector preserves both eigenspaces, gamma_1 exchanges them.
    c = (2*(plus[t]+minus[t]), 2*(plus[t]-minus[t]))
    def magnetic_super(u):return (2*(plus[u]-minus[u]),2*(plus[u]+minus[u]))
    s = tuple((x-y)/2 for x,y in zip(magnetic_super(t+1),magnetic_super(t-1)))
    for earlier in (-1,1):
        tau=(earlier*(plus[t-1]-minus[t-1]),-earlier*(plus[t-1]+minus[t-1]))
        p = s[1]*tau[0]-s[0]*tau[1]
        delta=c[0]*tau[1]-c[1]*tau[0]
        assert delta == -4*earlier*(plus[t]*plus[t-1]+minus[t]*minus[t-1])
        assert delta*earlier < 0 and p == ((a-1/a)/2)*delta

def flux(n):
    # Integer angles in units of 2*pi/N^2; test both periodic seams.
    def link(x,y,d):return x if d==2 else (-n*y if x==n-1 else 0)
    for x,y in product(range(n),repeat=2):
        angle=link(x,y,1)+link((x+1)%n,y,2)-link(x,(y+1)%n,1)-link(x,y,2)
        assert angle % (n*n)==1

def projection():
    rng=np.random.default_rng(149)
    theta=2*np.pi*np.arange(11)/11
    modes=np.arange(1,6)
    c,s=rng.normal(size=(2,8,5,3))
    value=rng.normal(size=3)
    def sample(x):
        return (value + np.einsum('jk,ekr->ejr', np.cos(np.outer(x,modes))-1,c)
                + np.einsum('jk,ekr->ejr',np.sin(np.outer(x,modes)),s))
    inputs=sample(theta)
    angle=2*np.pi*np.arange(8192)/8192
    for z in [0,1,6*4*np.log(36)]:
        phi=rng.normal(size=8)
        full,odd=angular_ward(inputs,z*np.cos(phi),z*np.sin(phi))
        weights=np.exp(z*(np.cos(angle[None,:]-phi[:,None])-1))
        weights/=weights.sum(axis=1,keepdims=True)
        f=sample(angle)
        direct=np.einsum('ej,ejr->r',weights,f)/8
        odd_direct=np.einsum('ej,ejr->r',weights,f-sample(angle+np.pi))/4
        assert np.max(np.abs(full-direct))<1e-12
        assert np.max(np.abs(odd-odd_direct))<1e-12

if __name__=='__main__':
    for n in (36,39,42):
        flux(n)
        for m in (Fraction(-1,2592),Fraction(0),Fraction(1,2592)):exact_sector(n,m)
    projection()
    print("Three periodic fluxes, nine exact thermal inversions and six angular quadratures passed.")
