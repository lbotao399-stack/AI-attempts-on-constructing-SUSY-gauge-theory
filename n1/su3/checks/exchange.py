"""Check six double hits, the noisy Hessian and the marked signs."""
from fractions import Fraction
from itertools import combinations
import numpy as np
from finite import adj, close, su3, rng, eye

# Octet twirl over a finite subgroup in PSU(3).
z = np.exp(2j*np.pi/3)
a = np.arange(3)
gens = [adj(g) for g in (np.diag(z**a), np.roll(eye(3),1,axis=0),
                       z**np.outer(a,a)/np.sqrt(3), np.diag(z**(a*a)))]
group = [eye(8)]
keys = set()
for g in group:
    for h in gens:
        gh = g@h
        key = tuple(np.rint(gh.ravel()*1e6))
        if key not in keys:
            keys.add(key)
            group.append(gh)
    assert len(group) <= 217
R = np.array(group[1:])
assert len(R) == 216
close(np.einsum("aij,akl->ikjl",R,R)/len(R),
      np.einsum("ik,jl->ikjl",eye(8),eye(8))/8)

# Nonreal tests distinguish transpose from Hermitian conjugate.
U = rng.normal(size=(2,5,4,8))+1j*rng.normal(size=(2,5,4,8))
Q = np.array([adj(su3(1.1)) for _ in range(5)])
b = rng.normal(size=(4,4))
f = rng.normal(size=(2,5))
rows = np.einsum("is,iskt,sjt->ikj",f,U,Q)
shift = np.einsum("ikj,arj->aikr",rows,R)
for i,j in combinations(range(4),2):
    target = b[i,j]*(f[0]@f[1])-(rows[0,i]@rows[1,j]-rows[0,j]@rows[1,i])/8
    # Left coefficient tau1 tau2 psi_i psi_j, averaged over one root.
    direct = (b[i,j]*(f[0]@f[1])
              -shift[:,0,i]*shift[:,1,j]+shift[:,0,j]*shift[:,1,i])
    close(direct.mean(axis=0),target)
    close((direct-target).mean(axis=0),0)

# Linear part on an arbitrary chain of real coisometries, with a zero mode.
def noise(x):
    return (1-1/x)/2

sizes = [18,10,7,5,4]
ratios = [3,9,3,27,3]
n = sum(sizes)
start = np.cumsum([0]+sizes)
sl = [slice(i,j) for i,j in zip(start,start[1:])]
worst = np.inf
for _ in range(10):
    S = np.zeros((n,n))
    for i in range(1,len(sizes)):
        iso = np.linalg.qr(rng.normal(size=(sizes[i-1],sizes[i])))[0].T
        S[sl[i],sl[i-1]] = iso/np.sqrt(ratios[i])
    L = np.linalg.inv(eye(n)-S)
    v = np.linalg.qr(rng.normal(size=(sizes[0],sizes[0])))[0]
    angles = rng.normal(size=sizes[0])
    angles[0] = 0
    D = (v*((1-np.exp(1j*angles))/2))@v.T
    for m in [.0001,.01,.7,1.]:
        Dm = D*(1-m)+m*eye(sizes[0])
        H = np.diag(np.repeat(list(map(noise,ratios)),sizes)).astype(complex)
        H[sl[0],sl[0]] += np.linalg.inv(Dm)/ratios[0]
        K = L@H@L.T
        worst = min(worst,np.linalg.eigvalsh((K+K.conj().T)/2)[0])
        assert np.linalg.norm(np.linalg.inv(K),2) <= 4+2*np.sqrt(3)
assert worst >= 1/(3*(1+1/np.sqrt(3))**2)

# Independent substitution of the two stationary odd sources, i.e.
# a pullback of the entire alternating coefficient in (p1,p2,t1,t2).
x,y,w = (Fraction(288,j**7) for j in (2,3,4))
entries = {(0,1):-x,(0,3):-y,(1,2):y,(2,3):-w}
pull = [(-y/x,0),(0,-y/x),(1,0),(0,1)]
def wedge(s,t):
    return s[0]*t[1]-s[1]*t[0]
k = sum(c*wedge(pull[i],pull[j]) for (i,j),c in entries.items())
assert k == -(x*w-y*y)/x < 0
assert k+w == y*y/x > 0
print("216 octet rotations, 6 alternating readings, 40 noisy inverses and signed exchange passed")
