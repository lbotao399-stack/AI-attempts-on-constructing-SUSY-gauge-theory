#!/usr/bin/env python3
"""Complete conditional degree-26 joint remainder tensor, with dyadic intervals.

All arithmetic is integer/rational. The executed boundary data are six
compatible coaxial original staples, N=36 and J=228. Source coefficients
remain open. This is not an evaluated physical current or gauge integral.
"""

from __future__ import annotations
from fractions import Fraction
from hashlib import sha1, sha256
from math import comb, factorial
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
PRECISION = 4096
SCALE = 1 << PRECISION
ZERO = (0, 0)
ONE = (SCALE, SCALE)


def verify_inputs():
    manifest=json.loads((HERE/'source_provenance.json').read_text())
    assert manifest['input_commit']=='24f76c47a2763848e40f95aaaa58f7ffc485c0eb'
    repository=HERE.parents[5]
    actual_repository_files=0
    for item in manifest['inputs']:
        data=(HERE/item['copied_as']).read_bytes()
        assert len(data)==item['bytes']
        assert sha256(data).hexdigest()==item['sha256']
        assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==item['git_blob']
        original=repository/item['repository_path']
        if original.is_file():
            assert original.read_bytes()==data
            actual_repository_files+=1
    assert len(manifest['inputs'])==5
    return actual_repository_files


def ceildiv(a, b):
    assert b > 0
    return -((-a)//b)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[1], a[1]-b[0]


def times_integer(a, n):
    return (a[0]*n, a[1]*n) if n >= 0 else (a[1]*n, a[0]*n)


def times_fraction(a, n, d=1):
    assert d > 0
    a = times_integer(a, n)
    return a[0]//d, ceildiv(a[1], d)


def mul(a, b):
    products = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return min(products)//SCALE, ceildiv(max(products), SCALE)


def square(a):
    lo = 0 if a[0] <= 0 <= a[1] else min(a[0]*a[0], a[1]*a[1])
    return lo//SCALE, ceildiv(max(a[0]*a[0], a[1]*a[1]), SCALE)


def divide(a, b):
    assert b[0] > 0
    lows = [x*SCALE//y for x in a for y in b]
    highs = [ceildiv(x*SCALE, y) for x in a for y in b]
    return min(lows), max(highs)


def positive_log_ratio(denominator):
    """2 atanh(1/denominator), with integer-rounded terms and exact tail."""
    power = denominator
    degree = 1
    lower = upper = 0
    count = 0
    while True:
        term_denominator = degree * power
        lower += (2*SCALE)//term_denominator
        upper += ceildiv(2*SCALE, term_denominator)
        count += 1
        next_power = power * denominator**2
        next_degree = degree + 2
        # Subsequent denominators increase; geometric bound begins next term.
        tail = ceildiv(2*SCALE*denominator**2,
                       next_degree*next_power*(denominator**2-1))
        if tail <= 1:
            return (lower, upper+tail), count
        power, degree = next_power, next_degree


def actual_beta():
    log2, terms2 = positive_log_ratio(3)
    log_three_halves, terms3 = positive_log_ratio(5)
    log36 = add(times_integer(log2, 4), times_integer(log_three_halves, 2))
    beta = times_integer(log36, 4)
    assert 14*SCALE < beta[0] < beta[1] < 15*SCALE
    return beta, {'log2_terms': terms2, 'log_three_halves_terms': terms3}


def bessel_all(argument, maximum_order):
    """All I_n(argument), positive series with decreasing rational tails."""
    half = times_fraction(argument, 1, 2)
    quarter_square = square(half)
    initial = ONE
    values = []
    term_counts = []
    for order in range(maximum_order+1):
        if order:
            initial = times_fraction(mul(initial, half), 1, order)
        term = initial
        total = term
        index = 0
        while True:
            next_term = times_fraction(mul(term, quarter_square), 1,
                                       (index+1)*(index+order+1))
            next_ratio = times_fraction(quarter_square, 1,
                                        (index+2)*(index+order+2))
            if next_ratio[1] < SCALE:
                tail = ceildiv(next_term[1]*SCALE, SCALE-next_ratio[1])
                if tail <= 16:
                    values.append((total[0], total[1]+tail))
                    term_counts.append(index+1)
                    break
            total = add(total, next_term)
            term = next_term
            index += 1
            assert index < 1800
    return values, {'maximum_order': maximum_order,
                    'maximum_positive_terms': max(term_counts),
                    'total_positive_terms': sum(term_counts)}


def integer_convolution(a, b):
    """Exact nonnegative convolution by carry-free integer packing."""
    assert a and b and min(a) >= 0 and min(b) >= 0
    coefficient_limit = min(len(a),len(b))*max(a)*max(b)
    if not coefficient_limit:
        return [0]*(len(a)+len(b)-1)
    width = (coefficient_limit.bit_length()+7)//8
    packed_a = int.from_bytes(b''.join(x.to_bytes(width,'little') for x in a),'little')
    packed_b = int.from_bytes(b''.join(x.to_bytes(width,'little') for x in b),'little')
    size = len(a)+len(b)-1
    result = (packed_a*packed_b).to_bytes(width*size,'little')
    return [int.from_bytes(result[i*width:(i+1)*width],'little') for i in range(size)]


def positive_polynomial_product(a, b):
    lower = integer_convolution([x[0] for x in a], [x[0] for x in b])
    upper = integer_convolution([x[1] for x in a], [x[1] for x in b])
    return [(x//SCALE, ceildiv(y,SCALE)) for x,y in zip(lower,upper)]


def signed_integer_convolution(a, b):
    ap=[max(x,0) for x in a]; an=[max(-x,0) for x in a]
    bp=[max(x,0) for x in b]; bn=[max(-x,0) for x in b]
    terms=[integer_convolution(ap,bp),integer_convolution(an,bn),
           integer_convolution(ap,bn),integer_convolution(an,bp)]
    return [x+y-z-t for x,y,z,t in zip(*terms)]


def signed_polynomial_product(a, b):
    am=[(x+y)//2 for x,y in a]
    bm=[(x+y)//2 for x,y in b]
    ar=[max(m-x,y-m) for m,(x,y) in zip(am,a)]
    br=[max(m-x,y-m) for m,(x,y) in zip(bm,b)]
    center=signed_integer_convolution(am,bm)
    errors=[integer_convolution([abs(x) for x in am],br),
            integer_convolution(ar,[abs(x) for x in bm]),integer_convolution(ar,br)]
    radius=[sum(x) for x in zip(*errors)]
    return [((c-r)//SCALE,ceildiv(c+r,SCALE)) for c,r in zip(center,radius)]


def signed_sum_products(pairs):
    total=ZERO
    for a,b in pairs:
        total=add(total,mul(a,b))
    return total


def positive_sum_products(pairs):
    lower = upper = 0
    for a,b in pairs:
        assert a[0] >= 0 and b[0] >= 0
        lower += a[0]*b[0]
        upper += a[1]*b[1]
    return lower//SCALE, ceildiv(upper,SCALE)


def fourier_tensors(beta, cutoff):
    bessel_beta, first_work = bessel_all(beta, cutoff+1)
    characters = [divide(times_integer(bessel_beta[n+1],2*(n+1)), beta)
                  for n in range(cutoff+1)]
    positive_fourier = [ZERO]*(cutoff+1)
    for n in range(cutoff,-1,-1):
        positive_fourier[n] = add(characters[n],positive_fourier[n+2]
                                  if n+2 <= cutoff else ZERO)
    finite = [positive_fourier[abs(k)] for k in range(-cutoff,cutoff+1)]
    second = positive_polynomial_product(finite,finite)
    fourth = positive_polynomial_product(second,second)
    sixth = positive_polynomial_product(fourth,second)
    assert sixth == sixth[::-1]
    radius = 6*cutoff
    bessel_six, six_work = bessel_all(times_integer(beta,6),radius+28)
    bessel_twelve, twelve_work = bessel_all(times_integer(beta,12),28)
    full, mixed, retained, error = [],[],[],[]
    for label in range(29):
        a = bessel_twelve[label]
        c = positive_sum_products((sixth[k+radius],bessel_six[abs(label-k)])
                                  for k in range(-radius,radius+1))
        d = positive_sum_products((sixth[k+radius],sixth[label-k+radius])
                                  for k in range(-radius,radius+1)
                                  if -radius <= label-k <= radius)
        e = add(sub(a,times_integer(c,2)),d)
        assert e[0] > 0  # positive Laurent coefficients, certified after subtraction
        full.append(a); mixed.append(c); retained.append(d); error.append(e)
    return {'full':full,'mixed':mixed,'retained':retained,'error':error}, {
        'character_labels_retained':cutoff+1,
        'finite_six_star_laurent_radius':radius,
        'low_fourier_coefficients_per_weight':29,
        'bessel_work':[first_work,six_work,twelve_work],
        'all_error_fourier_coefficients_positive_after_joint_subtraction':True},finite


def zero_staple_fourier(finite, cutoff):
    """Three +identity and three -identity staples, including all characters.

    P(z)P(-z)=P_even(z²)^2-z² P_odd(z²)^2 is exact. The complete
    finite star is its cube. Work in z²; no source coefficient is removed.
    """
    assert cutoff%2==0
    even=positive_polynomial_product(finite[::2],finite[::2])
    odd=positive_polynomial_product(finite[1::2],finite[1::2])
    pair=[sub(value,odd[i-1] if 1<=i<=len(odd) else ZERO)
          for i,value in enumerate(even)]
    pair2=signed_polynomial_product(pair,pair)
    pair3=signed_polynomial_product(pair2,pair)
    radius=3*cutoff
    assert len(pair3)==2*radius+1
    residual=[times_integer(value,-1) for value in pair3]
    residual[radius]=add(ONE,residual[radius])
    weights={name:[] for name in ('full','mixed','retained','error')}
    for label in range(29):
        if label%2:
            for name in weights:
                weights[name].append(ZERO)
            continue
        compressed=label//2
        a=ONE if label==0 else ZERO
        c=pair3[radius+compressed]
        d=signed_sum_products((pair3[k+radius],pair3[compressed-k+radius])
                              for k in range(-radius,radius+1)
                              if -radius<=compressed-k<=radius)
        direct=signed_sum_products((residual[k+radius],residual[compressed-k+radius])
                                   for k in range(-radius,radius+1)
                                   if -radius<=compressed-k<=radius)
        three=add(sub(a,times_integer(c,2)),d)
        intersection=(max(direct[0],three[0]),min(direct[1],three[1]))
        assert intersection[0]<=intersection[1]
        for name,value in zip(weights,(a,c,d,intersection)):
            weights[name].append(value)
    return weights,{'full_staple_argument':0,'positive_staples':3,'negative_staples':3,
                    'complete_finite_laurent_radius':6*cutoff,
                    'exact_kernel_odd_fourier_coefficients':0,
                    'direct_polynomial_square_and_three_term_contraction_agree':True}


def power_moments(fourier):
    out=[]
    for degree in range(27):
        total=ZERO
        for j in range(degree+1):
            difference=sub(fourier[abs(degree-2*j)],fourier[abs(degree-2*j+2)])
            total=add(total,times_integer(difference,comb(degree,j)))
        out.append(times_fraction(total,1,2**degree))
    return out


def radial(power, scalar_degree, spatial_pairs):
    total=ZERO
    for k in range(spatial_pairs+1):
        total=add(total,times_integer(power[scalar_degree+2*k],
                                      (-1)**k*comb(spatial_pairs,k)))
    return total


def interval_ldl(matrix):
    dimension=len(matrix)
    lower=[[ZERO for _ in range(dimension)] for _ in range(dimension)]
    diagonal=[]
    for j in range(dimension):
        pivot=matrix[j][j]
        for k in range(j):
            pivot=sub(pivot,mul(square(lower[j][k]),diagonal[k]))
        if pivot[0] <= 0:
            return None
        diagonal.append(pivot)
        lower[j][j]=ONE
        for i in range(j+1,dimension):
            coefficient=matrix[i][j]
            for k in range(j):
                coefficient=sub(coefficient,mul(mul(lower[i][k],lower[j][k]),diagonal[k]))
            lower[i][j]=divide(coefficient,pivot)
    return diagonal


def complete_space_certificate(powers, exponent=1600, boundary='six identical unit staples'):
    normalization=powers['full'][0]
    records=[]
    for angular_degree in range(14):
        dimension=14-angular_degree
        full=[radial(powers['full'],k,angular_degree)
              for k in range(2*dimension-1)]
        error=[radial(powers['error'],k,angular_degree)
               for k in range(2*dimension-1)]
        difference=[divide(sub(a,times_integer(e,1<<exponent)),normalization)
                    for a,e in zip(full,error)]
        pivots=interval_ldl([[difference[i+j] for j in range(dimension)]
                            for i in range(dimension)])
        assert pivots is not None, ('relative_operator_bound_failed',angular_degree)
        records.append({'angular_degree':angular_degree,'radial_matrix_dimension':dimension,
                        'full_angular_multiplicity':2*angular_degree+1,
                        'positive_ldl_pivots':[encode(v) for v in pivots]})
    assert sum(r['radial_matrix_dimension']*r['full_angular_multiplicity'] for r in records)==1015
    return {'source_space_dimension':1015,'all_angular_degrees_retained':list(range(14)),
            'squared_error_relative_to_full_weighted_source_norm':'<2^-%d'%exponent,
            'conditional_boundary_scope':boundary+'; no remaining gauge integration',
            'blocks':records}


def encode(interval):
    return [format(interval[0],'x'),format(interval[1],'x')]


def reduced_square_slots():
    out=[]
    for scalar in (0,1):
        for i in range(27-scalar):
            for j in range(27-scalar-i):
                for k in range(27-scalar-i-j):
                    if any(a%2 for a in (i,j,k)):
                        out.append({'powers':[scalar,i,j,k],'exact_zero':True})
                    else:
                        pairs=(i//2,j//2,k//2)
                        total=sum(pairs)
                        factor=Fraction(factorial(total),factorial(2*total+1))
                        for a in pairs:
                            factor *= Fraction(factorial(2*a),factorial(a))
                        out.append({'powers':[scalar,i,j,k],'radial_slot':[scalar,total],
                                    'angular_factor':[factor.numerator,factor.denominator]})
    assert len(out)==6930
    return out


def all_radial_tensors(powers):
    keys=[(0,k) for k in range(14)]+[(1,k) for k in range(13)]
    values={name:[radial(power,a,k) for a,k in keys] for name,power in powers.items()}
    single=[{'slot':[a,k],**{name:encode(values[name][i]) for name in values}}
            for i,(a,k) in enumerate(keys)]
    joint=[]
    for i,left in enumerate(keys):
        for j,right in enumerate(keys):
            # The complete squared product remainder retains the mixed term.
            value=add(sub(mul(values['full'][i],values['full'][j]),
                          times_integer(mul(values['mixed'][i],values['mixed'][j]),2)),
                      mul(values['retained'][i],values['retained'][j]))
            joint.append({'left_slot':list(left),'right_slot':list(right),'joint_error':encode(value)})
    assert len(joint)==729
    return single,joint


def only_single_radial_tensors(powers):
    return [{'slot':[a,k],**{name:encode(radial(power,a,k))
                            for name,power in powers.items()}}
            for a,k in [(0,k) for k in range(14)]+[(1,k) for k in range(13)]]


def exact_conditional_diagnostics(powers):
    full=powers['full'][0]
    mixed=powers['mixed'][0]
    error=powers['error'][0]
    odd=powers['error'][1]
    difference=sub(full,mixed)
    assert (error[0]<<1668)>full[1]
    assert (error[1]<<1667)<full[0]
    assert (difference[0]<<1044)>full[1]
    assert (difference[1]<<1043)<full[0]
    assert odd[0]*10**6>996507*error[1]
    assert odd[1]*10**6<996508*error[0]
    # Complete two-star constant-source square, with mixed term retained.
    pair=add(sub(square(full),times_integer(square(mixed),2)),
             square(powers['retained'][0]))
    full_pair=square(full)
    assert (pair[0]<<1667)>full_pair[1]
    assert (pair[1]<<1666)<full_pair[0]
    return {
        'single_star_error_square_over_full_weight_square':{'strict_lower':'2^-1668','strict_upper':'2^-1667'},
        'even_odd_source_pair_1_q0':{'strict_lower_after_dividing_by_error_zeroth_moment':'996507/1000000',
                                    'strict_upper_after_dividing_by_error_zeroth_moment':'996508/1000000',
                                    'nonzero':True},
        'full_minus_weighted_mixed_over_full':{'strict_lower':'2^-1044','strict_upper':'2^-1043'},
        'two_star_error_square_over_full_weight_square':{'strict_lower':'2^-1667','strict_upper':'2^-1666'},
        'physical_mixed_current_center_claimed':False,
    }


def basic_exact_checks():
    assert integer_convolution([3,0,2],[1,4])==[3,12,2,8]
    assert signed_integer_convolution([3,0,-2],[-1,4])==[-3,12,2,-8]
    assert reduced_square_slots()[0]['powers']==[0,0,0,0]
    # Complete source-space and square-space dimensions on S^3.
    assert sum(n*n for n in range(1,15))==1015
    assert sum(n*n for n in range(1,28))==6930
    # Exact Fourier-to-Haar moments for the unweighted full sphere.
    pure=[ONE]+[ZERO]*28
    moments=power_moments(pure)
    for degree,moment in enumerate(moments):
        expected=Fraction(0) if degree%2 else Fraction(comb(degree,degree//2),4**(degree//2)*(degree//2+1))
        assert moment[0] <= expected*SCALE <= moment[1]
    return True


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-certificate',action='store_true')
    args=parser.parse_args()
    original_input_files_checked=verify_inputs()
    assert basic_exact_checks()
    beta,log_work=actual_beta()
    # Strict rational logarithm comparison verifies ceil(64 log 36)-2=228.
    assert 229*SCALE < 16*beta[0] <=16*beta[1] <230*SCALE
    fourier,work,finite=fourier_tensors(beta,228)
    powers={name:power_moments(value) for name,value in fourier.items()}
    operator=complete_space_certificate(powers)
    single,joint=all_radial_tensors(powers)
    diagnostics=exact_conditional_diagnostics(powers)
    zero_fourier,zero_work=zero_staple_fourier(finite,228)
    zero_powers={name:power_moments(value) for name,value in zero_fourier.items()}
    zero_operator=complete_space_certificate(zero_powers,1500,'three +identity and three -identity unit staples')
    zero_radial=only_single_radial_tensors(zero_powers)
    zero_error=zero_powers['error'][0]
    zero_full=zero_powers['full'][0]
    assert (zero_error[0]<<1597)>zero_full[1]
    assert (zero_error[1]<<1596)<zero_full[0]
    assert all(zero_powers['error'][n]==ZERO for n in range(1,27,2))
    tensor={'schema':'complete-original-star-degree26-joint-remainder-v1',
            'dyadic_denominator_power':PRECISION,
            'single_star_common_positive_factor':'36^-48',
            'joint_two_star_common_positive_factor':'36^-96',
            'encoded_intervals':'signed hexadecimal integer endpoints divided by2^4096',
            'single_star_radial_slots':single,'joint_two_star_radial_slots':joint,
            'all_reduced_degree26_monomial_slots':reduced_square_slots(),
            'complete_source_operator_certificate':operator,
            'zero_staple_complete_source_tensor':{
                'single_star_radial_slots':zero_radial,
                'reuse_every_one_of_the_6930_monomial_slots':True,
                'complete_source_operator_certificate':zero_operator}}
    tensor_bytes=(json.dumps(tensor,sort_keys=True,separators=(',',':'))+'\n').encode()
    receipt={'author':'ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension',
             'human_operator':'Li Botao','input_commit':'24f76c47a2763848e40f95aaaa58f7ffc485c0eb',
             'original_period':36,'beta':'4 log36','character_cutoff':228,
             'conditional_staples':[[1,0,0,0]]*6,
             'source_coefficients':'All degree<=13 coefficients open; no physical source assigned',
             'precision_bits':PRECISION,'beta_interval':encode(beta),'logarithm_work':log_work,
             'contraction_work':work,'complete_source_dimension':1015,
             'exact_conditional_diagnostics':diagnostics,
             'zero_staple_contraction_work':zero_work,
             'zero_staple_relative_squared_error_bound':'<2^-1500',
             'zero_staple_zeroth_ratio':{'strict_lower':'2^-1597','strict_upper':'2^-1596'},
             'zero_staple_odd_error_moments':'exactly zero by complete kernel parity; all source directions retained',
             'complete_square_tensor_slots':6930,'joint_star_radial_slots':729,
             'all_mixed_terms_retained':True,'all_source_parities_retained':True,
             'single_star_relative_squared_error_bound':'<2^-1600',
             'two_star_relative_squared_error_bound':'<2^-1596',
             'actual_physical_current_or_second_moment_evaluated':False,
             'remaining_gauge_integral_evaluated':False,'actual_current_margin_proved':False,
             'score_increment':0,'reviewed_score':'1011/25=40.44',
             'tensor_sha256':sha256(tensor_bytes).hexdigest(),
             'tensor_bytes':len(tensor_bytes),
             'primary_exact_groups':['actual-cutoff logarithm and Bessel intervals',
                                     'complete positive and signed character contractions',
                                     'complete 6930-entry Haar square tensors and mixed entries',
                                     'full 1015-dimensional operator comparisons including zero staple',
                                     'complete two-star joint tensor with weighted mixed term'],
             'proof_sha256':sha256((HERE/'complete_joint_source_remainder.md').read_bytes()).hexdigest(),
             'source_provenance_sha256':sha256((HERE/'source_provenance.json').read_bytes()).hexdigest(),
             'source_input_copies_checked':5,
             'source_inequality_strict_only_for_nonzero_complete_polynomial':True,
             'verifier_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
    tensor_path=HERE/'complete_joint_staple_tensor.json'
    receipt_path=HERE/'complete_joint_staple_certificate.json'
    if args.write_certificate:
        tensor_path.write_bytes(tensor_bytes)
        receipt_path.write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
    else:
        assert tensor_path.read_bytes()==tensor_bytes
        assert json.loads(receipt_path.read_text())==receipt
    print(json.dumps({'passed':True,'complete_source_dimension':1015,
                      'complete_square_tensor_slots':6930,'joint_radial_slots':729,
                      'relative_squared_error_bound':'<2^-1600',
                      'tensor_sha256':receipt['tensor_sha256'],'tensor_bytes':len(tensor_bytes),
                      'source_input_copies_checked':5,'actual_repository_input_files_checked':original_input_files_checked,
                      'physical_current_margin_proved':False,'score_increment':0},sort_keys=True))


if __name__=='__main__':
    main()
