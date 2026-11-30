"""Independent full Gaussian logarithmic derivative check; no physical integral."""
import json
from fractions import Fraction
from pathlib import Path
import hashlib
import sympy as s


def clean(a):
    return a.applyfunc(s.expand)


def annihilation(slot):
    a = s.zeros(16)
    for mask in range(16):
        if mask & (1 << slot):
            a[mask ^ (1 << slot), mask] = (-1)**((mask & ((1 << slot)-1)).bit_count())
    return a


def exterior(a):
    g = s.zeros(16)
    for i in range(16):
        ii = [k for k in range(4) if i & (1 << k)]
        for j in range(16):
            jj = [k for k in range(4) if j & (1 << k)]
            if len(ii) == len(jj):
                g[i,j] = a.extract(ii,jj).det()
    return g


c = [annihilation(i) for i in range(4)]
rotation = s.Matrix([[s.Rational(3,5),-s.Rational(4,5)],
                     [s.Rational(4,5),s.Rational(3,5)]])
B = s.kronecker_product(rotation*s.diag(1,4)*rotation.T,s.eye(2))
Bi = B.inv()
G = B.det()*exterior(Bi)
Gi = exterior(B)/B.det()
assert G*Gi == s.eye(16)
A = s.zeros(4)
for i,j,value in [(0,1,s.Rational(1,3)),(0,2,s.I/5),(1,3,s.Rational(2,7)),(2,3,-s.I/11)]:
    A[i,j]=value;A[j,i]=-value
pairgen = -sum((A[i,j]*c[i]*c[j] for i in range(4) for j in range(i+1,4)),s.zeros(16))
assert pairgen**3 == s.zeros(16)
left = s.eye(16)+pairgen+pairgen**2/2
left_inverse = s.eye(16)-pairgen+pairgen**2/2
right,right_inverse = left.H,left_inverse.H
F = clean(left*G*right)
Fi = clean(right_inverse*Gi*left_inverse)
assert clean(F*Fi) == s.eye(16)
rows = [clean(c[i]-sum((A.H[i,j]*c[j].H for j in range(4)),s.zeros(16))) for i in range(4)]
q = [clean(sum((Bi[i,j]*rows[j] for j in range(4)),s.zeros(16))) for i in range(4)]
for i in range(4):
    assert clean(Fi*c[i]*F-q[i]) == s.zeros(16)
    for j in range(4):
        assert clean(rows[i]*rows[j]+rows[j]*rows[i]) == s.zeros(16)
        metric=(s.eye(4)+A.H*A)[i,j]
        assert clean(rows[i]*rows[j].H+rows[j].H*rows[i]-metric*s.eye(16)) == s.zeros(16)
results=[]
for family in range(2):
    Bp=s.kronecker_product(s.Matrix([[s.Rational(1+family,3),s.Rational(2,7)],
                                     [s.Rational(2,7),-s.Rational(1,5+family)]]),s.eye(2))
    Ap=s.zeros(4)
    for i,j,value in [(0,1,s.I/13),(0,3,s.Rational(2+family,17)),(1,2,-s.Rational(3,19)),(2,3,s.I/23)]:
        Ap[i,j]=value;Ap[j,i]=-value
    assert Bp*B!=B*Bp
    lp=-sum((Ap[i,j]*c[i]*c[j] for i in range(4) for j in range(i+1,4)),s.zeros(16))
    R=Bp*Bi
    holes=sum((R[i,j]*c[j]*c[i].H for i in range(4) for j in range(4)),s.zeros(16))
    inverse_derivative=-Bi*Bp*Bi
    Gp=s.zeros(16)
    minor_derivatives=0
    for mask_row in range(16):
        selected_rows=[k for k in range(4) if mask_row & (1 << k)]
        for mask_column in range(16):
            selected_columns=[k for k in range(4) if mask_column & (1 << k)]
            if len(selected_rows)!=len(selected_columns):
                continue
            minor=Bi.extract(selected_rows,selected_columns)
            derivative_minor=inverse_derivative.extract(selected_rows,selected_columns)
            derivative=0
            for column in range(len(selected_columns)):
                varied=s.MutableDenseMatrix(minor)
                varied[:,column]=derivative_minor[:,column]
                derivative+=varied.det()
            Gp[mask_row,mask_column]=B.det()*(s.trace(Bi*Bp)*minor.det()+derivative)
            minor_derivatives+=1
    assert minor_derivatives==70
    assert clean(Gp-G*holes)==s.zeros(16)
    Fp=clean(left*lp*G*right+left*Gp*right+left*G*right*lp.H)
    assert Fp.H==Fp and Fp*F!=F*Fp
    first=-sum((Ap[i,j]*q[i]*q[j] for i in range(4) for j in range(i+1,4)),s.zeros(16))
    middle=sum((R[i,j]*rows[j]*c[i].H for i in range(4) for j in range(4)),s.zeros(16))
    last=lp.H
    assert clean(Fi*Fp-first-middle-last)==s.zeros(16)
    assert clean(right_inverse*holes*right-middle)==s.zeros(16)
    results.append({'family':family,'complete_logarithmic_derivative':True,
                    'determinant_and_exterior_derivative_combined_as_holes':True,
                    'noncommuting_density_and_pairing_variations':True,
                    'exterior_minors_differentiated_independently':minor_derivatives})

cap=Fraction(2592,2591)
assert Fraction(16,5)**2>10
safe=90*cap**2+18*Fraction(16,5)*cap+9
assert safe<157
assert Fraction(65,24)+Fraction(1,100)<Fraction(11,4)
assert 2+20*cap**2<23 and 276<17**2
assert Fraction(11,4)**7<36**2
assert Fraction(2169,7)**2*23<1494**2
# Independent integration-by-parts check in the free ordered source algebra.
# No relation between distinct density or source matrices is imposed.
ku,kv,k,vu,vv,vup,vvp=s.symbols('ku kv k vu vv vup vvp', nonzero=True)
fui,fvi,lu,lv,lup,lvp=s.symbols('fui fvi lu lv lup lvp', commutative=False)
right_boundary=-2*kv*lv*fvi-k*(vvp*lv/vv+lvp)*fvi
left_boundary=-2*ku*fui*lu-k*fui*(vup*lu/vu+lup)
ordered=right_boundary+left_boundary
wanted=k*(2*ku/k*(lv*fvi-fui*lu)-(vvp*lv/vv+lvp)*fvi-fui*(vup*lu/vu+lup))
assert s.expand(ordered.subs(kv,-ku)-wanted)==0
assert s.expand(right_boundary.subs(kv,-ku)-wanted)!=0
assert s.expand(left_boundary-wanted)!=0
assert s.expand(wanted-wanted.xreplace({lu:fui, fui:lu}))!=0
assert s.expand(wanted-wanted.xreplace({lv:fvi, fvi:lv}))!=0
# The exterior transfer factors are retained as ordered symbols.
transfer,emiddle,bmiddle=s.symbols('transfer emiddle bmiddle',commutative=False)
for middle in (emiddle,bmiddle,emiddle+bmiddle/2):
    actual_mark=transfer*middle*transfer
    assert s.expand(transfer*actual_mark-actual_mark*transfer
                    -transfer*(transfer*middle-middle*transfer)*transfer)==0

# Both complete ordered thermal terms survive the centered difference.
# The finite matrix only checks this algebra, not a physical spectrum.
transfer=s.diag(2,3,5)
emiddle=s.Matrix([[1,2+s.I,3],[2-s.I,-1,s.I],[3,-s.I,2]])
bmiddle=s.Matrix([[2,1-s.I,2*s.I],[1+s.I,3,4],[-2*s.I,4,-2]])
thermal=[]
for period in (36,39):
    t=period//3
    def terms(separation):
        traced=s.trace(transfer**(period-separation)*
                       (emiddle.H*transfer**separation*bmiddle+
                        bmiddle.H*transfer**separation*emiddle))/2
        contact=s.trace(transfer**period*(emiddle.H*bmiddle+bmiddle.H*emiddle))/2
        first=s.trace(transfer**(period-separation)*emiddle.H*
                      (transfer**separation*bmiddle-bmiddle*transfer**separation))/2
        second=s.trace(transfer**(period-separation)*bmiddle.H*
                       (transfer**separation*emiddle-emiddle*transfer**separation))/2
        assert s.expand(traced-contact-first-second)==0
        return traced,contact,first,second
    previous,following=terms(t-1),terms(t+1)
    assert previous[1]==following[1]
    assert s.expand(previous[0]-following[0]-previous[2]+following[2]
                    -previous[3]+following[3])==0
    assert previous[2]!=following[2] and previous[3]!=following[3]
    thermal.append({'N':period,'both_arcs_retained':True,
                    'contact_centered_difference_zero':True,
                    'both_ordered_commutator_differences_nonzero':True})

record={'passed':True,'additional_primary_groups':0,'additional_diagnostic_groups':0,
        'full_Fock_dimension':16,'complete_four_mode_cases':results,
        'density_derivative_strict_rational_upper':str(safe),'density_ceiling':157,
        'complete_kernel_coefficient_ceiling':1494,
        'noncommutative_kernel_two_boundary_orders_checked':True,
        'both_actual_mark_exterior_transfer_factors_retained':True,
        'inherited_thermal_sewing_checks':thermal,
        'physical_integral_evaluated':False,
        'positive_actual_electric_norm_comparison_certified':False,
        'input_commit':'d2523fc3f19e31023578dde473d782831036443c',
        'input_tree':'8f6df1afea6e9bf41b6636f923acabc8a212c36f'}
receipt=Path(__file__).with_name('root_commutator_review_replay.json')
assert receipt.is_file()
assert record==json.loads(receipt.read_text())
print(json.dumps(record,sort_keys=True))
