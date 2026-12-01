#!/usr/bin/env python3
"""Exact finite checks accompanying the analytic full-flat covering proof.

Standard library only. This verifies finite word geometry, rational SU(2)
identities and inequalities. It does not integrate a physical Ward observable.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt
from pathlib import Path
import hashlib
import json

UNIT = (F(1), F(0), F(0), F(0))


def multiply(a, b):
    return (
        a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
        a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
        a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
        a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0],
    )


def inverse(a):
    return (a[0], -a[1], -a[2], -a[3])


def distance_squared(a, b):
    return sum((u-v)**2 for u, v in zip(a, b))


def rational_unit(a, b, c):
    ss = a*a+b*b+c*c
    q = ((1-ss)/(1+ss), 2*a/(1+ss), 2*b/(1+ss), 2*c/(1+ss))
    assert sum(x*x for x in q) == 1
    return q


def step(x, mu, n):
    return tuple((z+1) % n if i == mu else z for i, z in enumerate(x))


def path_word(x):
    return [mu for mu in range(4) for _ in range(x[mu])]


def swap_surface(word, ranks, n):
    """Bubble the actual oriented path, recording basepoint of each face."""
    word = list(word)
    faces = []
    while True:
        changed = False
        position = (0, 0, 0, 0)
        for j in range(len(word)-1):
            a, b = word[j:j+2]
            if ranks[a] > ranks[b]:
                faces.append((position, min(a,b), max(a,b)))
                word[j], word[j+1] = b, a
                changed = True
            position = step(position, word[j], n)
        if not changed:
            return word, faces


def transport(word, links, n):
    position, value = (0,0,0,0), UNIT
    for mu in word:
        value = multiply(value, links[(position,mu)])
        position = step(position,mu,n)
    return value


def plaquette(links, x, mu, nu, n):
    return multiply(multiply(multiply(links[(x,mu)], links[(step(x,mu,n),nu)]),
                             inverse(links[(step(x,nu,n),mu)])),
                    inverse(links[(x,nu)]))


def check_geometry():
    links_checked = 0
    swaps_checked = 0
    cycles_checked = 0
    for n in (2,3,4):
        for x in product(range(n), repeat=4):
            for mu in range(4):
                seam = x[mu] == n-1
                ranks = {nu: (0 if nu==mu else nu+1) for nu in range(4)} if seam else dict(enumerate(range(4)))
                actual, faces = swap_surface(path_word(x)+[mu], ranks, n)
                target = ([mu]*n if seam else [])+path_word(step(x,mu,n))
                assert actual == target
                count = sum(x[nu] for nu in range(mu+1,4))
                if seam:
                    count += n*sum(x[nu] for nu in range(mu))
                assert len(faces)==count
                assert len(set(faces))==count
                assert count <= 3*n*(n-1)
                links_checked += 1
                swaps_checked += count
        for mu,nu in combinations(range(4),2):
            word, faces = swap_surface([mu]*n+[nu]*n,{mu:1,nu:0},n)
            assert word == [nu]*n+[mu]*n
            assert len(faces)==n*n==len(set(faces))
            cycles_checked += 1
    return {"rooted_link_word_identities":links_checked,
            "distinct_plaquette_swaps":swaps_checked,
            "cycle_rectangles":cycles_checked}


def make_field(n, denominator, constant=False):
    links = {}
    for x in product(range(n),repeat=4):
        for mu in range(4):
            if constant:
                abc = [F(0),F(0),F(0)]
                abc[mu%3]=F(1,denominator)
            else:
                number = 1+mu+4*sum(x[j]*n**j for j in range(4))
                abc = [F((number*prime)%7-3,denominator) for prime in (3,5,11)]
            links[(x,mu)] = rational_unit(*abc)
    return links


def check_fields():
    results=[]
    for n,denominator,constant in ((2,17,False),(2,2000,False),(3,101,False),(3,500,True)):
        links=make_field(n,denominator,constant)
        errors={}
        for x in product(range(n),repeat=4):
            for mu,nu in combinations(range(4),2):
                errors[(x,mu,nu)]=distance_squared(UNIT,plaquette(links,x,mu,nu,n))
        half_action=sum(errors.values())
        assert half_action>0
        holonomies=[transport([mu]*n,links,n) for mu in range(4)]
        largest_ratio=F(0)
        number_checked=0
        for x in product(range(n),repeat=4):
            px=transport(path_word(x),links,n)
            for mu in range(4):
                endpoint=step(x,mu,n)
                pp=transport(path_word(endpoint),links,n)
                gauged=multiply(multiply(px,links[(x,mu)]),inverse(pp))
                seam=x[mu]==n-1
                expected=holonomies[mu] if seam else UNIT
                ranks={nu:(0 if nu==mu else nu+1) for nu in range(4)} if seam else dict(enumerate(range(4)))
                _,faces=swap_surface(path_word(x)+[mu],ranks,n)
                actual_error=distance_squared(gauged,expected)
                local_bound=len(faces)*sum(errors[face] for face in faces)
                assert actual_error<=local_bound
                assert actual_error<=3*n*(n-1)*half_action
                largest_ratio=max(largest_ratio,actual_error/(3*n*(n-1)*half_action))
                number_checked+=1
        for mu,nu in combinations(range(4),2):
            error=distance_squared(multiply(holonomies[mu],holonomies[nu]),multiply(holonomies[nu],holonomies[mu]))
            assert error<=n*n*half_action
        results.append({"N":n,"rational_link_parameter_denominator":denominator,
                        "constant_noncommuting":constant,"link_inequalities":number_checked,
                        "cycle_inequalities":6,"strict_global_link_reserve":largest_ratio<1,
                        "positive_action":True})
    return results


def sqrt_upper(value, denominator=10**6):
    numerator=(value.numerator*denominator**2+value.denominator-1)//value.denominator
    rr=isqrt(numerator)
    if rr*rr<numerator:
        rr+=1
    return F(rr,denominator)


def check_commuting_lemma():
    branch_counts={"central":0,"circle":0}
    pairs=0
    for sample in range(1,181):
        denominator=(7,19,101,1009,10007)[sample%5]
        matrices=[]
        for j in range(4):
            v=[F(((sample+j*7)*p)%11-5,denominator) for p in (3,5,7)]
            matrices.append(rational_unit(*v))
        maximum=max(distance_squared(multiply(a,b),multiply(b,a)) for a,b in combinations(matrices,2))
        if maximum==0:
            continue
        eta=min(F(2),sqrt_upper(maximum))
        assert maximum<=eta*eta
        r2=[sum(z*z for z in q[1:]) for q in matrices]
        pivot=max(range(4),key=lambda j:r2[j])
        if 2*r2[pivot]<=eta:
            branch_counts["central"]+=1
            for q,rr in zip(matrices,r2):
                assert 2-2*abs(q[0])<=2*rr<=eta
        else:
            branch_counts["circle"]+=1
            a=matrices[pivot]
            for b in matrices:
                dot=sum(u*v for u,v in zip(a[1:],b[1:]))
                perpendicular2=sum(u*u for u in b[1:])-dot*dot/r2[pivot]
                commutator2=distance_squared(multiply(a,b),multiply(b,a))
                assert commutator2==4*r2[pivot]*perpendicular2
                assert 0<=perpendicular2<=1
                assert perpendicular2<=eta*eta/(4*r2[pivot])
                # Exactly equivalent to 2-2 sqrt(1-s^2)<=eta for eta<=2.
                assert perpendicular2<=eta-eta*eta/4
                pairs+=1
    assert all(branch_counts.values())
    return {"quadruple_branches":branch_counts,"exact_centralizer_commutator_identities":pairs}


def check_constants():
    for n in range(2,101):
        for epsilon in (F(1),F(1,2),F(1,10**12)):
            assert F(3*(n-1),n)*epsilon**2<4
    assert 8*42**2==14112
    assert 128*42**2==225792
    assert 8+F(1,2592)+F(1,2)<9
    return {"flat_tube_floor_N42":"epsilon^4/14112",
            "finite_cover_floor_N42":"epsilon^4/225792",
            "epsilon":"1/1000000000000",
            "finite_cover_action_floor":"1/(225792*10^48)",
            "representative_count_bound":"((16*10^12+1)^3-1)*(16*10^12)^4",
            "full_original_majorana_coordinates_N42":12*42**4,
            "mass_derivative_cauchy_radius":"1/2"}


def main():
    result={"scope":"finite exact checks of an analytic full-compact covering theorem; no physical Ward integration",
            "geometry":check_geometry(),"rational_fields":check_fields(),
            "SU2_lemma":check_commuting_lemma(),"constants":check_constants(),
            "passed":True}
    source=Path(__file__).read_bytes()
    result["verifier_sha256"]=hashlib.sha256(source).hexdigest()
    destination=Path(__file__).with_name("flat_cover_verification.json")
    destination.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
