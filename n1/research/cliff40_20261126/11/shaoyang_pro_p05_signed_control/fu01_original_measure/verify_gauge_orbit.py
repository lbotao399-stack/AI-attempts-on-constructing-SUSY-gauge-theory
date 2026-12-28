#!/usr/bin/env python3
"""New exact gauge/center orbit geometry and original-law budget checks."""
from fractions import Fraction as F
from itertools import product
from math import factorial
import json

ONE = (F(1), F(0), F(0), F(0))

def qmul(a, b):
    # Hamilton convention: q0 I - i sum_j qj sigma_j.
    x, y, z, w = a
    X, Y, Z, W = b
    return (x*X-y*Y-z*Z-w*W,
            x*Y+y*X+z*W-w*Z,
            x*Z+z*X+w*Y-y*W,
            x*W+w*X+y*Z-z*Y)

def qinv(a):
    return (a[0], -a[1], -a[2], -a[3])

def qsign(s, a):
    return tuple(s*x for x in a)

def norm2(a):
    return sum(x*x for x in a)

def distance2(a, b):
    return sum((x-y)**2 for x,y in zip(a,b))

def stereo(v):
    n = sum(x*x for x in v)
    return ((1-n)/(1+n),) + tuple(2*x/(1+n) for x in v)

def shift(x, mu, n):
    y = list(x)
    y[mu] = (y[mu]+1) % n
    return tuple(y)

def parent(x):
    mu = next(i for i in range(4) if x[i] != 0)
    p = list(x)
    p[mu] -= 1
    return tuple(p), mu

def tree(n):
    sites = list(product(range(n), repeat=4))
    edges = set(parent(x) for x in sites if any(x))
    assert len(edges) == n**4-1
    for x in sites:
        y, depth = x, 0
        while any(y):
            p, mu = parent(y)
            assert shift(p,mu,n) == y
            assert sum(p) == sum(y)-1
            y = p
            depth += 1
        assert depth == sum(x) <= 4*(n-1)
    return sites, edges

def gauge_fix(u, n, sites):
    gamma = {(0,0,0,0): ONE}
    for x in sorted(sites,key=sum):
        if not any(x):
            continue
        p,mu = parent(x)
        gamma[x] = qmul(gamma[p],u[p,mu])
    fixed = {}
    for (x,mu),v in u.items():
        y = shift(x,mu,n)
        fixed[x,mu] = qmul(qmul(gamma[x],v),qinv(gamma[y]))
    return fixed,gamma

tree_checks = []
for n in (3,4,6):
    sites, edges = tree(n)
    assert 4*n**4-len(edges) == 3*n**4+1
    tree_checks.append({"N":n,"sites":n**4,"tree_edges":len(edges),
                        "free_edges":3*n**4+1,"max_depth":4*(n-1)})

# New exact noncommuting SU(2) field; no old sign/positive-box fixture.
n = 3
sites, tree_edges = tree(n)
u = {}
h = {}
for x in sites:
    h[x] = stereo((F(1+sum(x)%2,4), F((x[0]+1)%3,5), F((x[2]+2)%3,7)))
    assert norm2(h[x]) == 1
    for mu in range(4):
        u[x,mu] = stereo((F((x[0]+mu)%3,5),
                          F((x[1]+2*mu+1)%3,7),
                          F((x[2]+x[3]+mu+1)%3,9)))
        assert norm2(u[x,mu]) == 1
fixed,gamma = gauge_fix(u,n,sites)
assert all(fixed[e] == ONE for e in tree_edges)
transformed = {}
for (x,mu),v in u.items():
    transformed[x,mu] = qmul(qmul(h[x],v),qinv(h[shift(x,mu,n)]))
fixed_transformed,_ = gauge_fix(transformed,n,sites)
root_h = h[0,0,0,0]
root_rotation_negative_controls = 0
for e,v in fixed.items():
    expected = qmul(qmul(root_h,v),qinv(root_h))
    assert fixed_transformed[e] == expected
    if e not in tree_edges and fixed_transformed[e] != fixed[e]:
        root_rotation_negative_controls += 1
assert root_rotation_negative_controls > 0

# Central link dressings must survive as signs on the free links.
signs = {(x,mu):(-1 if (x[0]*x[1]+(mu+1)*x[(mu+2)%4])%2 else 1)
         for x in sites for mu in range(4)}
dressed = {e:qsign(signs[e],v) for e,v in u.items()}
fixed_dressed,_ = gauge_fix(dressed,n,sites)
zeta = {(0,0,0,0):1}
for x in sorted(sites,key=sum):
    if any(x):
        p,mu = parent(x)
        zeta[x] = zeta[p]*signs[p,mu]
center_negative_controls = 0
for (x,mu),v in fixed.items():
    sign = zeta[x]*signs[x,mu]*zeta[shift(x,mu,n)]
    assert fixed_dressed[x,mu] == qsign(sign,v)
    if (x,mu) not in tree_edges and fixed_dressed[x,mu] != v:
        center_negative_controls += 1
assert center_negative_controls > 0

# Exact product-telescoping checks on new noncommuting compact links.
epsilon_test = F(1,1000)
perturbed = {}
for (x,mu),v in u.items():
    axis = (sum(x)+mu)%3
    a = [F(0),F(0),F(0)]
    a[axis] = epsilon_test/8
    small = stereo(a)
    perturbed[x,mu] = qmul(small,v)
    assert distance2(perturbed[x,mu],v) < epsilon_test**2
fixed_perturbed,_ = gauge_fix(perturbed,n,sites)
telescoping_checks = 0
for (x,mu),v in fixed.items():
    y = shift(x,mu,n)
    if (x,mu) not in tree_edges:
        bound = (sum(x)+sum(y)+1)*epsilon_test
        assert distance2(fixed_perturbed[x,mu],v) <= bound**2
        telescoping_checks += 1

# Elementary exact constants underlying the analytic net and heatbath proof.
e_upper = sum((F(1,factorial(k)) for k in range(5)),F(0)) + F(1,100)
assert e_upper == F(1631,600) < F(25,9)
assert e_upper < 3
assert F(8,3)**7 > 432
assert F(22,7)**3 < 32
heatbath_prefactor_upper = F(54)*F(22,7)*F(5,3)/25
assert heatbath_prefactor_upper == F(396,35) < 12
assert 81*12*4 == 3888
assert 3888*8 == 31104
assert 12*4**3 == 768

# New original N=432 scalar/net budgets. No inherited inertia is rerun.
n = 432
V = n**4
epsilon = F(9,3200000000000000)
delta = (8*(n-1)+1)*epsilon
assert delta == F(31041,3200000000000000)
assert 0 < 2*epsilon < 2*delta < 1
A0 = 13**3
D = 31104*A0*epsilon**3
per_volume = 768/epsilon**3 * D**4
assert 0 < D < 1
assert per_volume < F(1,10**96)
net_tree = (1+8/delta)**4
tree_cap = 3888*A0*(2*delta)**3
assert net_tree < 10**52
assert tree_cap < F(1,10**25)
tcap = F(1,2592)
Emax = (12*V*tcap+24)/(1-tcap)
assert Emax == F(417942270720,2591) < 162000000
assert F(1,2592) < F(3,175)
direct_decay = 96*V-81000000
tree_decay = 25*(3*V+1)-52-81000000
assert direct_decay == 3343456668096 > 3300000000000
assert tree_decay == 2612057803173 > 2600000000000
# Algebraic scaling for epsilon_N=c/N^2 in the general, analytic bound.
assert 4*3-3 == 9
assert 9*(-2) == -18
assert 4*F(3,2) == 6

print(json.dumps({
    "status":"PASS",
    "arithmetic":"exact integers and Fraction only",
    "tree_geometry":tree_checks,
    "new_rational_SU2_checks":{
        "all_original_links":len(u),
        "tree_gauge_covariance_checks":len(fixed),
        "center_pushforward_checks":len(fixed_dressed),
        "telescoping_free_edges":telescoping_checks,
        "missing_root_rotation_rejected_on_free_edges":root_rotation_negative_controls,
        "missing_center_sign_rejected_on_free_edges":center_negative_controls,
        "old_sign_or_positive_box_replays":0,
    },
    "heatbath_and_net_constants":{
        "e_rational_upper":str(e_upper),
        "heatbath_prefactor_upper":str(heatbath_prefactor_upper),
        "two_cap_conditional_coefficient":3888,
        "double_radius_coefficient":31104,
        "site_gauge_net_coefficient":768,
    },
    "N432":{
        "V":V,
        "epsilon":str(epsilon),
        "tree_delta":str(delta),
        "direct_per_volume_factor":str(per_volume),
        "strict_per_volume_upper":"10^-96",
        "whole_mass_Emax":str(Emax),
        "whole_mass_E_upper":162000000,
        "direct_physical_source_decay":direct_decay,
        "rounded_direct_decay":3300000000000,
        "tree_two_cap_upper":str(tree_cap),
        "tree_physical_source_decay":tree_decay,
        "rounded_tree_decay":2600000000000,
    },
    "analytic_allN_scaling":{
        "epsilon":"c/N^2, c>0 fixed; no claim of negative certificate at these radii",
        "V_logN_coefficient":-18,
        "V_loglogN_coefficient":6,
        "remainder":"O_c(V), uniform original physical mass cap",
    },
    "scope":"New geometry, gauge/center algebra, exact constants and scaling only. Probability estimates use the written original-law proof; no numerical Haar integral, old replay, full-negative-sector coverage or C14 closure."
},indent=2))
