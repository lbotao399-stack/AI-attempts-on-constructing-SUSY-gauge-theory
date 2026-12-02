"""Exact local trace coefficient and Haar-prior identities on the Cartan flux family."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from runpy import run_path


blade = run_path(str(Path(__file__).with_name('check_ward_flux_orientation.py')))['blade']


def spin_trace(path):
    # Steps occur in D†,D,D†,D order. The four hopping minus signs cancel.
    trace = 0
    for use_gamma in product((0,1), repeat=4):
        axes = []
        sign = 1
        for pos, ((mu,direction), use) in enumerate(zip(path, use_gamma)):
            if use:
                sign *= direction if pos%2 == 0 else -direction
                axes.append(mu)
        cliff_sign, leftover = blade(*axes)
        if not leftover:
            trace += 4*cliff_sign*sign
    return F(trace,16)


def check_closed_paths():
    steps = tuple(product(range(4), (-1,1)))
    answers = {plane: [] for plane in combinations(range(4),2)}
    for path in product(steps, repeat=4):
        position = [0]*4
        area = dict.fromkeys(answers, 0)
        for axis,direction in path:
            for other in range(axis):
                area[other,axis] += position[other]*direction
            position[axis] += direction
        if any(position) or not any(area.values()):
            continue
        (plane,value), = [(k,v) for k,v in area.items() if v]
        assert abs(value) == 1
        answers[plane].append(spin_trace(path))
    for terms in answers.values():
        assert terms == [F(-1,2)]*8
        # (1+2cos(2φ))''/2 = −4, and log|Pf| = (1/4)Tr log A.
        assert -sum(terms)*(-4)/8 == -2
    print('48 oriented plaquette words give the coefficient -2/c² in each plane')


def check_mixtures():
    for w, a in product((F(j,20) for j in range(21)), (F(1,2),F(2591,2592))):
        kappa = (a-1/a)/2
        f, b = (a**(h-1)/(1+a**36) for h in (12,24))
        def rows(x):
            return (2*kappa*x*(b-f), -2*kappa*x*(b+f),
                    2*kappa*(1+x)*(f-b), -2*kappa*(1-x)*(b+f))
        tau1,tau2,s1,s2 = (w*i+(1-w)*j for i,j in zip(rows(1),rows(F(-1,4))))
        assert (s2*tau1-s1*tau2)/(8*kappa**2*(f*f-b*b)) == (5*w-1)/4
    print('42 independent-history mixture determinants passed')


if __name__ == '__main__':
    check_closed_paths()
    check_mixtures()
