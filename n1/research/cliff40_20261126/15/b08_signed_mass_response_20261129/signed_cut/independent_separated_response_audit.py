"""Exact independent review calculations for the two original link fields.

This is review evidence, not a separate scientific score or a physical
gauge-integration certificate. All original color and spin entries are used.
"""
from itertools import product
from pathlib import Path
import hashlib
import json
import sympy as s

sigma = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
gamma = [s.kronecker_product(sigma[0], s.eye(2))] + [s.kronecker_product(sigma[1], x) for x in sigma]
assert [s.trace(gamma[0]), s.trace(gamma[0]**2), s.trace(gamma[0]*gamma[1]*gamma[2]*gamma[3])] == [0, 4, 0]
vertices = list(product(range(2), repeat=3))
records = []

for h in (s.Rational(1, 3), s.Integer(1)):
    links = [(s.eye(2) + s.I*h*x)/s.sqrt(1+h*h) for x in sigma]
    rotations = [s.simplify(s.Matrix(3, 3, lambda k,j:s.trace(sigma[k]*u*sigma[j]*u.H)/2)) for u in links]
    row = (2*h/(1+h*h))**2*s.Matrix.hstack(gamma[2]*gamma[3], gamma[3]*gamma[1], gamma[1]*gamma[2])
    for i,j,k in ((0,1,2), (1,2,0), (2,0,1)):
        x,y = links[i], links[j]
        leaves = [x*y*x.H*y.H, y*x.H*y.H*x, x.H*y.H*x*y, y.H*x*y*x.H]
        clover = s.simplify(sum((p-p.H for p in leaves), s.zeros(2))/8)
        assert clover == -s.I*(2*h/(1+h*h))**2*sigma[k]/2
        assert s.simplify(6*(2-s.trace(leaves[0]))) == (s.Rational(6,25) if h==s.Rational(1,3) else 6)
    wilson = sum((s.eye(3)-(r+r.T)/2 for r in rotations), s.zeros(3))
    assert wilson == 4*h*h/(1+h*h)*s.eye(3)
    dirac = sum((s.kronecker_product((r-r.T)/2, gamma[i+1]) for i,r in enumerate(rotations)), s.zeros(12))
    assert row*dirac == -4*h/(1+h*h)*gamma[1]*gamma[2]*gamma[3]*row
    assert row*row.H == 3*(2*h/(1+h*h))**4*s.eye(4)
    assert row*s.kronecker_product(s.eye(3), gamma[0]) == gamma[0]*row

    spatial = s.zeros(24)
    for v in vertices:
        for mu,r in enumerate(rotations):
            if v[mu]:
                continue
            w=list(v); w[mu]=1; w=tuple(w)
            j,k=vertices.index(v)*3,vertices.index(w)*3
            spatial[j:j+3,j:j+3] += s.eye(3)/2
            spatial[k:k+3,k:k+3] += s.eye(3)/2
            spatial[j:j+3,k:k+3] -= r/2
            spatial[k:k+3,j:j+3] -= r.T/2
    determinant = spatial.det(method='domain-ge')
    gap = s.factor(determinant/3**23)
    assert determinant>0
    assert gap>s.Rational(1, 2**100)
    full = s.BlockMatrix([[spatial+s.eye(24)/2,-s.eye(24)/2],[-s.eye(24)/2,spatial+s.eye(24)/2]]).as_explicit()
    temporal = s.BlockMatrix([[s.eye(24),s.eye(24)],[s.eye(24),-s.eye(24)]]).as_explicit()
    assert temporal.T*full*temporal == 2*s.diag(spatial,spatial+s.eye(24))
    spectral_parameter=s.symbols('z')
    if h==s.Rational(1,3):
        scaled=10*spatial
        expected_polynomial=(spectral_parameter-21)**2*(spectral_parameter-19)**3*(spectral_parameter-18)*(spectral_parameter-12)*(spectral_parameter-11)**3*(spectral_parameter-9)**2*(spectral_parameter**2-39*spectral_parameter+272)**3*(spectral_parameter**2-21*spectral_parameter+2)**3
        least_eigenvalue=(21-s.sqrt(433))/20
        assert least_eigenvalue>s.Rational(1,200)
    else:
        scaled=2*spatial
        expected_polynomial=(spectral_parameter-5)**2*(spectral_parameter-4)*(spectral_parameter-3)**6*(spectral_parameter-2)*(spectral_parameter-1)**2*(spectral_parameter**2-7*spectral_parameter+8)**3*(spectral_parameter**2-5*spectral_parameter+2)**3
        least_eigenvalue=(5-s.sqrt(17))/4
        assert least_eigenvalue>s.Rational(1,5)
    assert scaled.charpoly(spectral_parameter).as_expr().expand()==s.expand(expected_polynomial)

    mass = s.symbols('mass', real=True)
    a = mass+1+4*h*h/(1+h*h)
    b = 4*h/(1+h*h)
    rho = (a*a+1+b*b-s.sqrt((a*a+1+b*b)**2-4*a*a))/(2*a)
    rho_zero = s.simplify(rho.subs(mass,0))
    log_slope = s.simplify((s.diff(rho,mass)/rho).subs(mass,0))
    expected_rho = (11-6*s.sqrt(2))/7 if h==s.Rational(1,3) else (7-2*s.sqrt(10))/3
    expected_slope = 1/(7*s.sqrt(2)) if h==s.Rational(1,3) else -1/(3*s.sqrt(10))
    assert s.simplify(rho_zero-expected_rho)==0
    assert s.simplify(log_slope-expected_slope)==0
    assert rho_zero>0 and rho_zero<s.Rational(1,2)
    records.append({
        'link_parameter':str(h),
        'row_squared_norm':str(3*(2*h/(1+h*h))**4),
        'c2_prefactor_at_zero':str((6*(2*h/(1+h*h))**4/a).subs(mass,0)),
        'rho_at_zero':str(rho_zero),
        'derivative_log_rho_at_zero':str(log_slope),
        'spatial_cube_determinant':str(determinant),
        'complete_cube_gap_lower_bound':str(gap),
        'gap_exceeds_two_to_minus_100':True,
        'complete_spatial_cube_characteristic_polynomial':str(expected_polynomial),
        'complete_cube_least_eigenvalue':str(least_eigenvalue),
    })

# Independent exact scalar inverse verification with the antiperiodic seam.
# Both an even and an odd original admissible period are included.
rho,a=s.symbols('rho a', nonzero=True)
for N in (36,39):
    values=[(rho**j-rho**(N-j))/(a*(1/rho-rho)*(1+rho**N)) for j in range(N)]
    for j in range(N):
        previous=values[j-1] if j else -values[-1]
        following=values[j+1] if j+1<N else -values[0]
        difference=a*(rho+1/rho)*values[j]-a*(previous+following)
        assert s.cancel(difference-(1 if j==0 else 0))==0
    t=N//3
    centered=(values[t-1]-values[t+1])/2
    assert s.cancel(centered-(rho**t+rho**(N-t))/(2*a*(1+rho**N)))==0

result={
    'scope':'Independent internal analytic review evidence. No gauge-integrated Ward sign, admissible tuning or score claim.',
    'all_four_clover_leaves':True,
    'complete_twelve_entry_row_intertwining':True,
    'original_c2_spin_trace_normalization':True,
    'both_temporal_sectors_and_all_cube_colors_retained':True,
    'exact_review_groups':['both complete original current rows and action values','both exact antiperiodic separated-source normalizations and logarithmic root derivatives','both complete free-cube characteristic polynomials and strict good-event gaps'],
    'review_group_count':3,
    'antiperiodic_inverse_and_centered_difference_exact_periods':[36,39],
    'two_original_fields':records,
    'analytic_sign_argument':'For N>=36 and t=N/3, 0<rho<1/2 implies the logarithmic-power bracket is >t-1>=11. Hence the h=1/3 derivative is positive and h=1 derivative is negative.',
    'good_event_geometry':'The actual good-event implication is asserted only for beta>=4 and 2*ceil((c26*g^2)^(-1/2))+2<N; the finite-cut scalar identities need only 3|N and N>=36.',
    'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
