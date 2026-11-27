#!/usr/bin/env python3
"""Exact finite algebra and full path-incidence checks for the companion proof.

No lattice integral, arbitrary-volume estimate, or analytic inequality is
certified by this finite script. Those statements require the written proof.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent
checks = Counter()


def require(condition, group):
    if not condition:
        raise AssertionError(group)
    checks[group] += 1


def source_checks():
    registry = json.loads((ROOT / 'source_registry.json').read_text())
    for source in registry['sources']:
        raw = (ROOT / source['local_path']).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == source['sha256'], 'source_sha256')
        require(hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
                == source['git_blob'], 'source_git_blob')
    return registry['scientific_parent']


def path_incidence(period):
    """Generate every original unreduced path, including its exact reversal."""
    columns = Counter()
    visits = 0
    row_count = 0
    for root in product(range(0, period, 3), repeat=4):
        for mu in range(4):
            row = Counter()
            for offset in product(range(3), repeat=4):
                point = list(root)
                for nu in range(4):
                    for _ in range(offset[nu]):
                        row[(tuple(point), nu)] += 1
                        point[nu] = (point[nu] + 1) % period
                for _ in range(3):
                    row[(tuple(point), mu)] += 1
                    point[mu] = (point[mu] + 1) % period
                for nu in reversed(range(4)):
                    for _ in range(offset[nu]):
                        point[nu] = (point[nu] - 1) % period
                        row[(tuple(point), nu)] += 1
                expected_end = list(root)
                expected_end[mu] = (expected_end[mu] + 3) % period
                require(point == expected_end, 'path_endpoints')
                visits += 1
            require(sum(row.values()) == 891, 'path_row_counts')
            columns.update(row)
            row_count += 1
    require(len(columns) == 4 * period**4, 'complete_fine_links')
    for (point, nu), count in columns.items():
        residue = [x % 3 for x in point]
        tail = residue[nu] <= 1 and all(residue[j] == 0 for j in range(nu + 1, 4))
        expected = 3 + (8 * (2-residue[nu]) * 3**(3-nu) if tail else 0)
        require(count == expected, 'path_column_residue_counts')
    require(max(columns.values()) == 435, 'path_column_maximum')
    require(F(891, 81) * F(435, 81) == F(1595, 27), 'schur_constant')
    return {'period': period, 'coarse_bonds': row_count,
            'original_paths': visits, 'fine_bonds': len(columns),
            'row_traversals': 891, 'maximum_column_traversals': 435,
            'column_histogram': {str(k): v for k, v in sorted(Counter(columns.values()).items())}}


def haar_moments():
    """Full S^3 moments: int t^(2n) = Catalan(n)/4^n."""
    for n in range(49):
        moment = F(comb(2*n, n), (n+1) * 4**n)
        next_moment = F(comb(2*n+2, n+1), (n+2) * 4**(n+1))
        require(next_moment == moment * F(2*n+1, 2*n+4), 'haar_even_moment_recurrence')
        # Coefficient of kappa^(2n+1) in kappa int q_1^2 e^(kappa t)
        # equals its coefficient in int t e^(kappa t).
        require((moment-next_moment) / (3*factorial(2*n))
                == next_moment / factorial(2*n+1), 'haar_transverse_ibp_coefficients')
    require(F(1,2) - 2*F(1,8) == F(1,4), 'real_domain_constants')
    require(F(3,2) / F(1,4)**2 == 24, 'real_domain_constants')
    require(24 <= 4*16, 'real_domain_constants')
    require(4 * F(1595,27) == F(6380,27), 'real_domain_constants')
    require(F(2)*F(1,4) == F(1,2), 'physical_beta_chain_constant')


def jet_add(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, F(0)) + v
    return {k:v for k,v in out.items() if v}


def jet_mul(a, b):
    out = {}
    for (i,j), x in a.items():
        for (k,l), y in b.items():
            if i+k <= 1 and j+l <= 1:
                key=(i+k,j+l)
                out[key]=out.get(key,F(0))+x*y
    return {k:v for k,v in out.items() if v}


def jet_inverse(a):
    constant=a[(0,0)]
    h={k:v/constant for k,v in a.items() if k!=(0,0)}
    neg={k:-v for k,v in h.items()}
    total=jet_add({(0,0):F(1)}, neg)
    total=jet_add(total, jet_mul(h,h))
    return {k:v/constant for k,v in total.items()}


def score_checks():
    # Finite exponential families. Beta derivative is t, input derivative s.
    # Every probability is retained. These fixtures check normalized algebra.
    beta=F(16)
    p=[F(1,7),F(2,7),F(4,7)]
    for y in ((F(-1),F(0),F(1)),(F(-1,2),F(1,4),F(3,4))):
        for z in ((F(1),F(-2),F(3)),(F(1,5),F(2,5),F(-1,5))):
            weights=[]
            for probability, yi, zi in zip(p,y,z):
                # exp(t*y + beta*s*z + t*s*z), through degree (1,1).
                weights.append({(0,0):probability,(1,0):probability*yi,
                                (0,1):probability*beta*zi,
                                (1,1):probability*(zi+beta*yi*zi)})
            total={}
            for w in weights: total=jet_add(total,w)
            inv=jet_inverse(total)
            normalized=[jet_mul(w,inv) for w in weights]
            ey=sum(pi*yi for pi,yi in zip(p,y))
            ez=sum(pi*zi for pi,zi in zip(p,z))
            cov=sum(pi*(yi-ey)*(zi-ez) for pi,yi,zi in zip(p,y,z))
            for i in range(3):
                require(normalized[i].get((0,1),F(0)) == beta*(z[i]-ez)*p[i],
                        'normalized_input_scores')
                require(normalized[i].get((1,1),F(0)) ==
                        ((z[i]-ez)+beta*((z[i]-ez)*(y[i]-ey)-cov))*p[i],
                        'normalized_mixed_scores')
            require(sum(a.get((1,1),F(0)) for a in normalized)==0,
                    'normalization_contact_mass_zero')
            # Negative control: omitting the covariance has nonzero total mass.
            require(cov != 0, 'nonzero_normalization_contacts')


def history_checks():
    p=[F(1,6),F(1,3),F(1,2)]
    pp=[F(1,4),F(1,2),F(1,4)]
    kernel=[[F(1,2),F(1,3),F(1,6)],
            [F(1,5),F(2,5),F(2,5)],
            [F(1,7),F(2,7),F(4,7)]]
    ratio=[b/a for a,b in zip(p,pp)]
    first=sum(a*r*r for a,r in zip(p,ratio))
    require(sum(a*r for a,r in zip(p,ratio))==1, 'likelihood_normalization')
    require(sum(a*(r-1)**2 for a,r in zip(p,ratio))==first-1,
            'likelihood_chi_square_identity')
    for depth in (1,2,3,4):
        total=F(0); marg=[F(0)]*3; margp=[F(0)]*3
        for history in product(range(3), repeat=depth):
            a=p[history[0]]; b=pp[history[0]]
            for previous,current in zip(history,history[1:]):
                a*=kernel[previous][current];b*=kernel[previous][current]
            require(b/a == ratio[history[0]], 'history_likelihood_cancellation')
            total+=b*b/a;marg[history[-1]]+=a;margp[history[-1]]+=b
        require(total==first, 'depth_independent_second_moment')
        require(sum(b*b/a for a,b in zip(marg,margp))<=first,
                'terminal_conditional_second_moment')
    second_copy=sum(p[i]*p[j]*ratio[i]**2*ratio[j]**2
                    for i,j in product(range(3), repeat=2))
    require(second_copy==first**2, 'independent_copy_product')

    # Exact normalized exponential-family identity analogous to (14),
    # with counting probability replacing Haar in this algebra fixture.
    base=[F(2),F(3),F(5)]; change=[F(1,2),F(2),F(3,2)]
    z0=sum(base);z1=sum(a*b for a,b in zip(base,change))
    z2=sum(a*b*b for a,b in zip(base,change))
    prob=[a/z0 for a in base]
    rr=[z0*b/z1 for b in change]
    require(sum(a*r*r for a,r in zip(prob,rr))==z2*z0/z1**2,
            'exact_normalizer_second_difference')
    return p,pp,ratio,first


def complete_source_checks(p,pp,ratio,second_moment):
    # Complete exterior coefficient space on twelve labels: all 2^12 degrees.
    # Signed coefficients and a nontrivial input-dependent change are retained.
    labels=12
    weighted=[F(1,2)**mask.bit_count() for mask in range(1<<labels)]
    values=[[] for _ in p]; changed=[[] for _ in p]
    for mask in range(1<<labels):
        for state in range(3):
            sign=-1 if ((mask & (state+1)).bit_count()+state)%2 else 1
            value=F(sign*((mask%17)+1)*(state+1), (mask%7)+1)
            values[state].append(value)
            changed[state].append(value + F((-1)**(mask.bit_count()+state)*(state+2), 5))
    mean=[sum(p[s]*values[s][j] for s in range(3)) for j in range(1<<labels)]
    left=[]
    for j in range(1<<labels):
        direct=sum(pp[s]*values[s][j] for s in range(3))-mean[j]
        relative=sum(p[s]*(ratio[s]-1)*values[s][j] for s in range(3))
        require(direct==relative, 'complete_source_ratio_coefficients')
        direct_change=sum(pp[s]*changed[s][j]-p[s]*values[s][j] for s in range(3))
        split=sum(pp[s]*(changed[s][j]-values[s][j]) for s in range(3))+relative
        require(direct_change==split, 'complete_changing_source_coefficients')
        left.append(direct)
    norm_left=sum(w*abs(a) for w,a in zip(weighted,left))
    centered_norms=[sum(w*abs(a-b) for w,a,b in zip(weighted,values[s],mean))
                    for s in range(3)]
    l2_square=sum(p[s]*centered_norms[s]**2 for s in range(3))
    require(norm_left**2 <= (second_moment-1)*l2_square,
            'complete_banach_cauchy_schwarz')
    require(len(values[0])==4096, 'all_exterior_degrees_retained')
    require([sum(1 for mask in range(4096) if mask.bit_count()==n) for n in range(13)]
            == [comb(12,n) for n in range(13)], 'all_exterior_degrees_retained')
    return {'generators':12,'coefficient_count':4096,
            'degree_multiplicities':[comb(12,n) for n in range(13)]}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    source=source_checks()
    grids=[path_incidence(n) for n in (6,9)]
    haar_moments();score_checks()
    p,pp,ratio,second=history_checks()
    source_fixture=complete_source_checks(p,pp,ratio,second)
    payload={'scientific_parent':source,'status':'passed','checks':dict(sorted(checks.items())),
             'total_declared_checks':sum(checks.values()),'path_incidence':grids,
             'complete_source_fixture':source_fixture,
             'exact_constants':{'path_row_norm':'11','path_column_norm':'145/27',
                                'path_square_norm':'1595/27','fine_link_exponent':'6380/27',
                                'second_moment_fixture':str(second)},
             'scope':'Finite exact identities and source-pin checks; analytic uniformities require companion proof. No physical interacting lattice integral or B08 closure is asserted.'}
    target=ROOT/'physical_scale_kernel_comparison_certificate.json'
    if args.check:
        require(target.exists(), 'certificate_exists')
        # The existence check is operational, not counted in the frozen science total.
        del checks['certificate_exists']
        if json.loads(target.read_text())!=payload:
            raise AssertionError('Frozen certificate mismatch')
    else:
        target.write_text(json.dumps(payload,indent=2,sort_keys=True)+'\n')
    print('PASS: %d declared exact checks; complete 81-path counts and 4096 source coefficients.'
          % payload['total_declared_checks'])


if __name__=='__main__':
    main()
