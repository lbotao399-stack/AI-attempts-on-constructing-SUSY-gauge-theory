#!/usr/bin/env python3
"""Finite algebra/rational energy controls only; not the Wilson probability law."""
import itertools
import random
import sys
from fractions import Fraction as Q
from hashlib import sha1
from pathlib import Path

def blob(p):
    b=p.read_bytes()
    return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def main():
    d=Path(sys.argv[1])
    pins={
        "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
        "marked_angular_flux150.md":"8c78149b5bbf8e5ce6f5f93d73200871c4cb854d",
        "axial_marked_torque151.md":"a06fb27785fb63666c5590652f2e9242ba9b5357",
        "mask_gap154.md":"199289fca28db4431575d9f1cfdf02c29449ab5c",
        "relative_dense_heat157.md":"c20b65dc98efb3ad37268d173e7770dd4aedcece",
        "transported_heat_ward158.md":"3999db9b06897ba1766b2f9f4e16ce38a6bc39f0",
        "selector_ward159.md":"85100fe317ab4ef948bba5b2b429d0692c968a26"}
    assert all(blob(d/p)==x for p,x in pins.items())
    rng=random.Random(160)
    trial=0
    for step,rep in itertools.product((2,3,7,19), range(2,12)):
        for _ in range(9):
            gaps=[Q(0)]+[Q(rng.randrange(1,9),9) for _ in range(6)]
            h=[(1-lam/step)**rep for lam in gaps]
            m=[1-x for x in h]
            assert all(0<=y<=(Q(rep,step)*lam) for y,lam in zip(m,gaps))
            # v contains an arbitrarily large constant mode, invisible to E and I−H.
            v=[Q(10**8)]+[Q(rng.randrange(-20,21), 3) for _ in range(6)]
            f=[Q(rng.randrange(-10,11),5) for _ in range(7)]
            damped=sum(y*x*z for x,y,z in zip(f,m,v))
            energy=sum(lam*z*z for z,lam in zip(v,gaps))
            normf=sum(x*x for x in f)
            assert damped*damped <= Q(rep,step)*energy*normf
            assert sum(y*x*z for x,y,z in zip(f,m,[Q(0)]+v[1:]))==damped
            bare0, improved0, motion, correction_b, correction_i = [Q(rng.randrange(-120,121),13) for _ in range(5)]
            a0=bare0; bt=bare0+correction_b; at=bt-motion; it=improved0+correction_i
            assert at-a0 == correction_b-motion
            assert (-at-motion+it)-(-a0+improved0)==-correction_b+correction_i
            trial+=1
    gam,ell,width = Q(17,40),Q(21,40),Q(43,100)
    tau=2*(ell-gam); inc=1-ell+Q(1,5); cost=-Q(12,5)
    budgets = [tau,gam-Q(2,5),inc,cost+4*inc,cost+Q(8,5)+2*inc,
               cost+4*inc-tau/2,cost+Q(8,5)+2*inc-tau/2,
               width-Q(2,5),cost+Q(8,5)+2*inc-tau/2-width,Q(6,5)-2*width,
               1-Q(1,5)-width,tau-Q(19,100)]
    assert budgets == [Q(1,5),Q(1,40),Q(27,40),Q(3,10),Q(11,20),Q(1,5),Q(9,20),
                       Q(3,100),Q(1,50),Q(17,50),Q(37,100),Q(1,100)]
    print(f"PASS {len(pins)} input pins, {trial} exact gap-energy/constant-mode/two-slot sign cases, {len(budgets)} exact budgets")
if __name__=="__main__":
    main()
