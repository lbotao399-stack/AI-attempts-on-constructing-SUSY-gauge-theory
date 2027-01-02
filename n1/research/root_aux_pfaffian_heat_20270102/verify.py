"""Finite undivided principal-minor check; no physical continuum inference."""
import itertools, math
import numpy as np

# Standard Pfaffian by ordered first-row cofactor recursion (not Paper.pfaffian's 2^k k! multiple).
def pf(a):
    n=a.shape[0]
    if n == 0: return 1+0j
    if n % 2: return 0j
    result=0j
    for j in range(1,n):
        rem=[i for i in range(1,n) if i != j]
        result += (-1)**(j+1)*a[0,j]*pf(a[np.ix_(rem,rem)])
    return result

def random_skew(rng,n,scale=1):
    b=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    a=b-b.T
    return scale*a/np.linalg.norm(a,2)

rng=np.random.default_rng(21)
count=0; worst=0.
for n in (2,4,6,8):
    for trial in range(12):
        a=random_skew(rng,n)
        # Include matrices with exact zero rows/columns, hence zero full Pfaffian.
        if trial%3==0:
            a[-2:,:]=0; a[:,-2:]=0
        e=random_skew(rng,n,.001 if trial%2 else .1)
        b=a+e
        b=b/max(1.,np.linalg.norm(b,2))
        delta=np.linalg.norm(b-a,2)
        for m in range(0,n+1,2):
            for mask in itertools.combinations(range(n),m):
                aa=a[np.ix_(mask,mask)];bb=b[np.ix_(mask,mask)]
                pa,pb=pf(aa),pf(bb)
                assert abs(pa**2-np.linalg.det(aa)) < 5e-12
                assert abs(pb**2-np.linalg.det(bb)) < 5e-12
                bound=math.e*(m//2)*delta
                diff=abs(pa-pb)
                assert diff <= bound+1e-12
                if bound: worst=max(worst,diff/bound)
                count+=1
print(f'PASS {count} complex skew principal-minor comparisons; max observed / bound {worst:.9g}')
# Literal all-AP free squared singular values and lower determinant bound.
for n in range(1,17):
    p=(2*np.arange(n)+1)*np.pi/n
    p=(p+np.pi)%(2*np.pi)-np.pi
    a=[(1-np.cos(p)).reshape(tuple(n if j==i else 1 for j in range(4))) for i in range(4)]
    ss=[np.sin(p).reshape(tuple(n if j==i else 1 for j in range(4))) for i in range(4)]
    pp=[p.reshape(tuple(n if j==i else 1 for j in range(4))) for i in range(4)]
    mass=sum(a)-1
    h=np.sqrt(sum(r*r for r in ss)+mass*mass)
    sigma=np.sqrt((1+mass/h)/2)
    normp=np.sqrt(sum(r*r for r in pp))
    c=1/(7*np.pi)
    assert np.all(sigma>=c*np.minimum(1,normp)-2e-15)
    # Proof count yields -sum log sigma <= n^4[-log c+(2/pi)^4/4].
    assert -np.log(sigma).sum() <= n**4*(-np.log(c)+(2/np.pi)**4/4)+1e-9
print("PASS literal AP free singular value and determinant floor for N=1..16")
