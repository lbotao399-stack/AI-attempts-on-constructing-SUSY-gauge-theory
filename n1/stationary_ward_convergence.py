"""Finite Craig-block solve with certified coefficients and complete residual.

The original Craig bump, normalization and Fourier units are retained.
Rational Simpson enclosures include the bump denominator; Machin's
formula encloses pi.  A finite nonlinear Picard calculation uses rational
midpoints, then certifies its residual against the original coefficients,
including the infinite block tail.  No floating-point arithmetic is used.
"""

from fractions import Fraction
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from math import factorial
from pathlib import Path

from sympy import I, Matrix, Poly, Rational, expand, eye, symbols, zeros


def sibling(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(name + '.py'))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


Interval = sibling('nonconstant_quantum_control').Interval
waves = sibling('nonconstant_band_control')


def atan_interval(value, count=30):
    value = Fraction(value)
    partial = sum(((-1)**j * value**(2*j+1) / (2*j+1)
                   for j in range(count)), Fraction(0))
    next_term = (-1)**count * value**(2*count+1) / (2*count+1)
    return Interval(min(partial, partial + next_term), max(partial, partial + next_term))


PI = 16 * atan_interval(Fraction(1, 5)) - 4 * atan_interval(Fraction(1, 239))
PI_MID = (PI.lower + PI.upper) / 2
PI_ERROR = (PI.upper - PI.lower) / 2
AMPLITUDE = symbols('amplitude', real=True)


def exp_negative(value):
    """Enclose exp(-value), for a nonnegative rational value."""
    value = Fraction(value)
    assert value >= 0
    bits=Interval.scale.bit_length()-1
    if value >= bits+28:
        return Interval(0, Fraction(1, 2**(bits+28)))  # e>2
    squarings = 0
    while value > Fraction(1, 2):
        value /= 2
        squarings += 1
    term = Interval(1)
    partial = Interval(1)
    count=28
    while value**count/factorial(count)>Fraction(1,2**(bits+20)):
        count+=1
    for degree in range(1, count):
        term *= -value / degree
        partial += term
    tail = value**count/factorial(count)
    result = Interval(max(Fraction(0), partial.lower-tail), min(Fraction(1),partial.upper+tail))
    for _ in range(squarings):
        result = result**2
    return result


def sin_cos_point(value):
    """Outward rational enclosures, with exact half-angle reduction."""
    value = Fraction(value)
    doublings=0
    while abs(value)>Fraction(1,2):
        value/=2
        doublings+=1
    bits=Interval.scale.bit_length()-1
    count=20
    while abs(value)**(2*count)/factorial(2*count)>Fraction(1,2**(bits+20)):
        count+=1
    term, partial = Interval(1), Interval(1)
    for degree in range(1, count):
        term *= -value**2 / ((2*degree-1)*(2*degree))
        partial += term
    tail = abs(value)**(2*count)/factorial(2*count)
    cosine=Interval(partial.lower-tail, partial.upper+tail)
    term, partial=Interval(value),Interval(value)
    for degree in range(1,count):
        term *= -value**2/((2*degree)*(2*degree+1))
        partial += term
    tail=abs(value)**(2*count+1)/factorial(2*count+1)
    sine=Interval(partial.lower-tail,partial.upper+tail)
    for _ in range(doublings):
        sine,cosine=2*sine*cosine,2*cosine**2-1
    return sine,cosine


def set_precision(bits):
    """Increase arithmetic precision without changing physical coefficients."""
    global PI,PI_MID,PI_ERROR
    assert isinstance(bits,int) and bits>=40
    Interval.scale=2**bits
    count=bits//4+8
    PI=16*atan_interval(Fraction(1,5),count)-4*atan_interval(Fraction(1,239),count)
    PI_MID=(PI.lower+PI.upper)/2
    PI_ERROR=(PI.upper-PI.lower)/2
    craig_multipliers.cache_clear()


def verify_bump_derivatives():
    u = symbols('u', nonnegative=True)
    a = u + 64
    second = expand(a**4/16 - Rational(33, 8)*a**3 + 6*a**2)
    uprime_squared = a**4/16 - 4*a**3
    usecond = a**3/8 - 6*a**2
    fourth = expand(uprime_squared*(second.diff(u, 2)-2*second.diff(u)+second)
                    + usecond*(second.diff(u)-second))
    polynomials = [a**2/4, second, expand(a**2*(second.diff(u)-second)/4), fourth]
    bounds = [sum(abs(c)*factorial(degree[0]) for degree, c in Poly(p, u).terms())
              for p in polynomials]
    assert bounds == [Rational(2113, 2), Rational(101523, 4),
                      Rational(162687953, 4), Rational(5512959965, 4)]
    assert Fraction(191, 16320) > Fraction(1, 128)
    assert PI.lower > 3 and PI.upper < Fraction(22, 7)
    return tuple(Fraction(v) for v in bounds)


@lru_cache(None)
def craig_multipliers(period=4, maximum_index=7, mesh=512):
    """rho_hat(2*pi*n/period,0,0,0), from Craig Eq.137.

    Integrate the even half interval. The common exp(-64) and the
    normalization integral cancel exactly; beta itself is unchanged.
    """
    assert mesh > 0 and mesh % 2 == 0
    assert isinstance(period,int) and period>=1
    assert isinstance(maximum_index,int) and maximum_index>=0
    first, second, third, fourth = verify_bump_derivatives()
    denominator = Interval(0)
    numerators = {n:Interval(0) for n in range(1,maximum_index+1) if n%period}
    for j in range(mesh + 1):
        t = Fraction(j, 8*mesh)
        weight = (1 if j in (0, mesh) else 4 if j % 2 else 2)
        if j == mesh:
            bump = Interval(0)
        else:
            bump = exp_negative(4096*t*t/(1-64*t*t))
        denominator += weight*bump
        for n in numerators:
            central_p = 2*PI_MID*n/period
            value = sin_cos_point(central_p*t)[1]
            phase_error = 2*PI_ERROR*n*t/period
            value = Interval(value.lower-phase_error, value.upper+phase_error)
            numerators[n] += weight*bump*value
    denominator /= 24*mesh
    denom_error = fourth / (180*8**5*mesh**4)
    denominator = Interval(denominator.lower-denom_error, denominator.upper+denom_error)
    assert denominator.lower > Fraction(1, 256)
    output = {n:Interval(0) for n in range(period,maximum_index+1,period)}
    output[0]=Interval(1)
    for n, numerator in numerators.items():
        p_upper = 2*PI.upper*n/period
        bound = fourth+4*p_upper*third+6*p_upper**2*second+4*p_upper**3*first+p_upper**4
        error = bound/(180*8**5*mesh**4)
        numerator /= 24*mesh
        beta = Interval(numerator.lower-error, numerator.upper+error) / denominator
        sine=sin_cos_point(PI_MID*n/period)[0]
        phase_error=PI_ERROR*n/period
        sine=Interval(sine.lower-phase_error,sine.upper+phase_error)
        output[n] = (2*sine/(2*PI*n/period))**3 * beta
    return output


def rational(value):
    value = Fraction(value)
    return Rational(value.numerator, value.denominator)


def scalar_norm(value):
    real, imaginary = expand(value).as_real_imag()
    assert real.is_Rational and imaginary.is_Rational
    return abs(real)+abs(imaginary)


def polynomial_norm(polynomial, amplitude, order=0):
    return sum(scalar_norm(value.subs(AMPLITUDE, amplitude)) * abs(mode[0])**order
               for (mode, _), value in polynomial.items())


def field_norm(fields, amplitude, order=0):
    return sum(polynomial_norm(component, amplitude, order) for part in fields for component in part)


def field_substitute(fields, amplitude):
    return tuple([{key: expand(value.subs(AMPLITUDE, amplitude)) for key, value in component.items()}
                  for component in part] for part in fields)


def restrict(fields, maximum=6):
    return tuple([{key:value for key,value in component.items() if abs(key[0][0])<=maximum}
                  for component in part] for part in fields)


def block_component(polynomial, rho):
    output = {}
    for (mode, mask), value in polynomial.items():
        key = (mode[0] % 4, mask)
        output[key] = expand(output.get(key, 0) + rho[abs(mode[0])]*value)
    return {key:value for key,value in output.items() if value != 0}


def lifted_component(coarse, rho, precision):
    return {((n,0,0,0), mask): precision*rho[abs(n)]*coarse[n%4, mask]
            for n in range(-6,7) for mask in range(4)
            if rho[abs(n)] != 0 and (n%4,mask) in coarse and coarse[n%4,mask] != 0}


def free_inverse(fields, rho):
    """Exact finite rank-one alias solve, retaining original 6 and 2."""
    omega = waves.frequency
    output = ([{} for _ in range(12)], [{} for _ in range(12)])
    for q in range(4):
        fiber = [n for n in range(-6,7) if n % 4 == q]
        for component in range(12):
            for mask in range(4):
                f = {n: fields[0][component].get(((n,0,0,0),mask),0) for n in fiber}
                if not any(f.values()): continue
                if q==0:
                    result = {n:f[n]/(6 if n==0 else (omega*n)**2) for n in fiber}
                else:
                    high = sum(rho[abs(n)]**2/(omega*n)**2 for n in fiber)
                    source = sum(rho[abs(n)]*f[n]/(omega*n)**2 for n in fiber)
                    result = {n:(f[n]-6*rho[abs(n)]*source/(1+6*high))/(omega*n)**2 for n in fiber}
                for n,value in result.items():
                    if value != 0: output[0][component][((n,0,0,0),mask)] = expand(value)
        for color in range(3):
            for mask in range(4):
                f = {n:Matrix([fields[1][4*color+a].get(((n,0,0,0),mask),0) for a in range(4)]) for n in fiber}
                if not any(any(vector) for vector in f.values()): continue
                if q==0:
                    result = {n:(f[n]/2 if n==0 else -I*waves.gamma[0]*f[n]/(omega*n)) for n in fiber}
                else:
                    high = sum(rho[abs(n)]**2/(omega*n) for n in fiber)
                    schur_inverse = (eye(4)+2*I*waves.gamma[0]*high)/(1+4*high**2)
                    source = sum((rho[abs(n)]*(-I*waves.gamma[0])*f[n]/(omega*n) for n in fiber),zeros(4,1))
                    result = {n:(-I*waves.gamma[0])*(f[n]-2*rho[abs(n)]*schur_inverse*source)/(omega*n) for n in fiber}
                for n,vector in result.items():
                    for a,value in enumerate(vector):
                        if value != 0:output[1][4*color+a][((n,0,0,0),mask)]=expand(value)
    return output


def free_differential(fields):
    a, psi = fields
    boson = [{key: waves.frequency**2*key[0][0]**2*value for key,value in component.items() if key[0][0]} for component in a]
    zero_a = [{} for _ in range(12)]
    fermion = waves.dirac((zero_a,psi))
    return boson, fermion


def nonlinear(fields):
    full = waves.gauge_euler(fields), waves.dirac(fields)
    return waves.fields_add((1,full),(-1,free_differential(fields)))


def full_residual(fields, coarse, rho):
    result = waves.gauge_euler(fields), waves.dirac(fields)
    for part,precision in ((0,6),(1,2)):
        for component in range(12):
            blocked = block_component(fields[part][component],rho)
            displacement = dict(blocked)
            for key,value in coarse[part][component].items():displacement[key]=expand(displacement.get(key,0)-value)
            result[part][component] = waves.add((1,result[part][component]),(1,lifted_component(displacement,rho,precision)))
    return result


def norm_budget(fields, coarse, residual, rho, rho_error, amplitude):
    """Bound every missing original-coefficient and omitted-alias term."""
    gauge = (fields[0],[])
    fermion = ([],fields[1])
    a0, a1, a2 = (field_norm(gauge,amplitude,k) for k in range(3))
    f0, f1 = (field_norm(fermion,amplitude,k) for k in range(2))
    va = sum(scalar_norm(v.subs(AMPLITUDE,amplitude)) for c in coarse[0] for v in c.values())
    vf = sum(scalar_norm(v.subs(AMPLITUDE,amplitude)) for c in coarse[1] for v in c.values())
    displacement = []
    for part in (0,1):
        total=0
        for component in range(12):
            blocked=block_component(fields[part][component],rho)
            keys=set(blocked)|set(coarse[part][component])
            total += sum(scalar_norm((blocked.get(key,0)-coarse[part][component].get(key,0)).subs(AMPLITUDE,amplitude)) for key in keys)
        displacement.append(total)
    epsilon = rational(rho_error)
    omega_error = rational(PI_ERROR/2)
    omega = waves.frequency
    coefficient_error = (2*omega*omega_error+omega_error**2)*a2 + 4*omega_error*a0*a1 + omega_error*f1
    coefficient_error += (2*epsilon+epsilon**2)*(6*a0+2*f0) + epsilon*(6*va+2*vf)
    block_tail = Rational(16,27)*(6*(displacement[0]+epsilon*a0)+2*(displacement[1]+epsilon*f0))
    represented = field_norm(residual,amplitude)
    return represented+coefficient_error+block_tail, (represented,coefficient_error,block_tail), (a0,f0,va,vf)


def verify_finite_nonlinear_solve():
    enclosures=craig_multipliers()
    rho={n:rational((value.lower+value.upper)/2) for n,value in enclosures.items()}
    rho_error=max(sum((enclosures[abs(n)].upper-enclosures[abs(n)].lower)/2
                      for n in range(-6,7) if n%4==q) for q in range(4))
    waves.frequency=rational(PI_MID/2)
    epsilon=rational(rho_error)
    kappa=6*(2*epsilon+epsilon**2)+36*rational(PI_ERROR)*(2*rational(PI_MID)+rational(PI_ERROR))+12*rational(PI_ERROR)
    assert epsilon < Rational(1,100) and kappa < Rational(1,400)
    radius=Rational(1,2560)
    assert 45*Rational(101,100)*(16*radius+3*radius**2)<Rational(1,3)
    assert 45*Rational(101,100)*(8*radius**2+radius**3)<radius/4
    assert 45*6*Rational(101,100)<300
    assert 300/(1-Rational(1,3))==450
    coarse=([{} for _ in range(12)],[{} for _ in range(12)])
    coarse[0][3]={ (1,0):AMPLITUDE/2, (3,0):AMPLITUDE/2 }
    coarse[0][7]={ (1,0):AMPLITUDE/2, (3,0):AMPLITUDE/2 }
    coarse[1][4]={ (1,1):AMPLITUDE/2, (3,1):AMPLITUDE/2 }
    source=tuple([lifted_component(c,rho,precision) for c in coarse[part]] for part,precision in ((0,6),(1,2)))
    fields=([{} for _ in range(12)],[{} for _ in range(12)])
    for _ in range(2):
        right=waves.fields_add((1,source),(-1,restrict(nonlinear(fields))))
        fields=free_inverse(right,rho)
    assert any(value.coeff(AMPLITUDE,3)!=0 for c in fields[0] for value in c.values())
    assert any(value.coeff(AMPLITUDE,2)!=0 for c in fields[1] for value in c.values())
    residual=full_residual(fields,coarse,rho)
    amplitude=Rational(1,10**9)
    assert 3*amplitude < Rational(1,1228800)
    fine_norm=field_norm(fields,amplitude)+rational(PI.upper/2)*field_norm(fields,amplitude,1)
    assert fine_norm<radius
    eta,parts,norms=norm_budget(fields,coarse,residual,rho,rho_error,amplitude)
    field_error=60*eta
    assert field_error<Rational(1,10**6)
    assert 4*field_error**2<Rational(4,10**12)

    # Actual omitted n=7: its block coefficient has a strict lower bound.
    blocked=block_component(fields[0][3],rho)
    central_displacement=(coarse[0][3][3,0]-blocked.get((3,0),0)).subs(AMPLITUDE,amplitude)
    displacement_lower=abs(central_displacement)-epsilon*norms[0]
    assert displacement_lower>0
    beta_lower=1-(rational(PI.upper)*Rational(7,2))**2/128
    assert beta_lower>0
    rho7_lower=(Rational(1)/(rational(PI.upper)*Rational(7,2)))**3*beta_lower
    omitted_euler=waves.gauge_euler(fields)[3].get(((7,0,0,0),0),0)
    omitted_euler_bound=scalar_norm(omitted_euler.subs(AMPLITUDE,amplitude))
    nonzero_lower=6*rho7_lower*displacement_lower-omitted_euler_bound-parts[1]
    assert nonzero_lower>0

    # Exact amplitude tangent of the finite differentiable polynomial map.
    tangent=tuple([{key:expand(AMPLITUDE*value.diff(AMPLITUDE)) for key,value in c.items()} for c in part] for part in fields)
    tangent_residual=tuple([{key:expand(AMPLITUDE*value.diff(AMPLITUDE)) for key,value in c.items()} for c in part] for part in residual)
    assert any(value.coeff(AMPLITUDE,3)!=0 for c in tangent[0] for value in c.values())
    assert any(value.coeff(AMPLITUDE,2)!=0 for c in tangent[1] for value in c.values())
    # Bound the differentiated kinetic/nonlinear coefficient error directly.
    t0=field_norm((tangent[0],[]),amplitude)
    t1=field_norm((tangent[0],[]),amplitude,1)
    t2=field_norm((tangent[0],[]),amplitude,2)
    tf0=field_norm(([],tangent[1]),amplitude)
    tf1=field_norm(([],tangent[1]),amplitude,1)
    a0,a1=(field_norm((fields[0],[]),amplitude,j) for j in range(2))
    de=rational(PI_ERROR/2);om=waves.frequency
    tangent_coeff=(2*om*de+de**2)*t2+4*de*(t0*a1+a0*t1)+de*tf1
    tangent_coeff+=(2*epsilon+epsilon**2)*(6*t0+2*tf0)+epsilon*(6*norms[2]+2*norms[3])
    tangent_displacements=[]
    for part in (0,1):
        total=0
        for component in range(12):
            bt=block_component(tangent[part][component],rho)
            keys=set(bt)|set(coarse[part][component])
            total+=sum(scalar_norm((bt.get(key,0)-coarse[part][component].get(key,0)).subs(AMPLITUDE,amplitude)) for key in keys)
        tangent_displacements.append(total)
    tangent_tail=Rational(16,27)*(6*(tangent_displacements[0]+epsilon*t0)+2*(tangent_displacements[1]+epsilon*tf0))
    eta_tangent=field_norm(tangent_residual,amplitude)+tangent_coeff+tangent_tail
    response_error=60*eta_tangent+60*(16+6*radius)*field_error*360*(3*amplitude)
    assert response_error<Rational(1,10**6)
    ward_error=451*(4*radius+radius**2/2)*eta
    assert ward_error<Rational(1,10**7)
    print('Actual Craig Eq.137 Simpson/multiplier certificate: epsilon <', Rational(1,10**4))
    assert epsilon < Rational(1,10**4)
    print('Period (4,1,1,1), 13 retained Fourier labels, two exact nonlinear Picard steps.')
    print('Nonzero cubic gauge and quadratic gluino coefficients retained; no nonlinear alias folding.')
    print('Full field error < 1/1000000; stationary action-density error < 4/10^12.')
    print('Amplitude-weighted tangent error < 1/1000000; corrected Ward error < 1/10^7.')
    print('The original gauge-fixing Ward term remains; no full BV claim is made.')
    print('Actual omitted alias n=7 has strictly positive residual lower bound; setting its tail to zero fails.')
    print('Numerator, bump normalization, pi, finite-solve and infinite-alias errors are all included.')


def residual_accuracy_schedule(tolerance):
    """Finite rational budgets, frozen before varying the coarse input.

    The returned coefficient budget bounds both the complete retained-fiber
    multiplier error and absolute pi error. Refine actual certified quadrature
    and arithmetic until these budgets hold; this function does not replace
    that enclosure by an exact-multiplier oracle.
    """
    tolerance=Fraction(tolerance)
    if tolerance<=0:
        raise ValueError('The residual tolerance must be positive.')
    r=Fraction(1,2560);data=Fraction(1,1228800)
    R=1
    while True:
        tail=6*(r+data)*Fraction(16,27*(2*R-1)**2)
        tail+=(8*r/Fraction(256)+2*r*r+r**3)/Fraction(6*R+4)
        if tail<tolerance/4:
            break
        R*=2
    # pi<4, so this bounds the full Euler map on the retained support.
    euler_bound=8*(2*R+1)+6+16*r+3*r*r
    coefficient=Fraction(1,128)
    while True:
        kappa=6*(2*coefficient+coefficient**2)
        kappa+=4*(2*R+1)**2*coefficient*(8+coefficient)
        kappa+=4*(2*R+1)*coefficient
        coefficient_error=60*(kappa*r+coefficient*(8*r*r+r**3)+6*coefficient*data)
        if kappa<=Fraction(1,400) and euler_bound*coefficient_error<tolerance/4:
            break
        coefficient/=2
    n=0
    iteration_error=r
    while euler_bound*iteration_error>=tolerance/4:
        n+=1
        iteration_error/=3
    residual_bound=tail+euler_bound*(coefficient_error+iteration_error)
    assert residual_bound<3*tolerance/4
    return R,coefficient,n,residual_bound


def verify_uniform_bounds():
    r=Fraction(1,2560);data=Fraction(1,1228800)
    assert Fraction(10)+Fraction(16,9)+6*Fraction(16,9)*Fraction(11,9)==Fraction(670,27)<25
    assert 2*(27+Fraction(4,3)+2*Fraction(4,3)*9*Fraction(10,3))==Fraction(650,3)<217
    regularity=25*(6*data+8*r*r+r**3)+217*(18*data+r*r/4)
    assert regularity<Fraction(1,256)
    R=256
    tail=Fraction(16,27*(2*R-1)**2)
    nonlinear=(8*r/Fraction(256)+2*r*r+r**3)/Fraction(6*R+4)
    error=60*(6*(r+data)*tail+nonlinear)
    assert error<Fraction(1,10**6)
    for tolerance in (Fraction(1,10**6),Fraction(1,10**12)):
        R,coefficient,n,residual=residual_accuracy_schedule(tolerance)
        assert R>=1 and coefficient<=Fraction(1,100) and n>=1
        assert residual<3*tolerance/4
    print('Uniform exact-multiplier Galerkin limit: cutoff 256 gives field error < 1/10^6.')
    print('Finite coefficient perturbations and finite iteration error are added separately, not omitted.')
    print('Frozen cutoff/precision/iteration schedules leave certified full-residual evaluation slack.')


if __name__=='__main__':
    verify_uniform_bounds()
    verify_finite_nonlinear_solve()
    print('All finite stationary/Ward algorithm certificates passed with rational arithmetic.')
