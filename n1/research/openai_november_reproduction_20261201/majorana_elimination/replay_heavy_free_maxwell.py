from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial,prod
from concurrent.futures import ProcessPoolExecutor
from mpmath import iv
from check_finite_thermal_negative_ward import thermal_ward, rational_enclosure

DEN = 10**10
PERIODS = tuple(range(36, 100, 3)) + (108,120)
def check(n):
    iv.dps=42
    mass=Fraction(-1,2)
    p,d,r,_ = thermal_ward(n,mass)
    bounds = [rational_enclosure(z,DEN) for z in (p,d,r)]
    assert bounds[0][1]<0 and bounds[1][0]>0, (n,bounds)
    return n,bounds

def constants(cutoff=22):
    T=iv.mpf(0)
    U=iv.mpf(0)
    for n in combinations_with_replacement(range(cutoff+1),3):
        if not any(n):
            continue
        mult=(factorial(3)//prod(factorial(n.count(k)) for k in set(n)))*2**sum(k!=0 for k in n)
        z=2*iv.pi*iv.sqrt(sum(k*k for k in n))
        a=iv.exp(-z/3)
        b=iv.exp(-2*z/3)
        denom=1-iv.exp(-z)
        T+=mult*z*(a+b)/denom
        U+=mult*z*z*(a-b)/denom
    l=cutoff+1
    assert (iv.mpf(l+1)/l)**4*iv.exp(-2)<iv.mpf(1)/2
    # Shell count ≤26 l², 6 l<z<11 l, and 1/(1−exp(−z))<2.
    tail_T=8*26*11*l**3*iv.exp(-2*l)
    tail_U=8*26*121*l**4*iv.exp(-2*l)
    T+=iv.mpf([0,tail_T.b])
    U+=iv.mpf([0,tail_U.b])
    return T,U

if __name__ == "__main__":
    iv.dps=42
    T,U=constants()
    print("10^10 times T,U,U/(4T)",*[rational_enclosure(v,DEN) for v in (T,U,U/(4*T))],flush=True)
    with ProcessPoolExecutor(max_workers=5) as ex:
        for n,bounds in ex.map(check, PERIODS):
            print(n,*bounds,flush=True)
