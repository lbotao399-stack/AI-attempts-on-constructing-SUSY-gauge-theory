"""Exact calculations for the assembled-port comparison. No floating point."""
import itertools
import json
from fractions import Fraction
from collections import Counter
import sympy as s


def check(test):
    if not test:
        raise ValueError("failed exact assertion")


def equal(A, B):
    check(all(s.expand(e) == 0 for e in A-B))


def symmetric_square(A):
    # Act on symmetric tensors, not a transcription of a port declaration.
    basis = s.Matrix([[1,0,0],[0,1/s.sqrt(2),0],[0,1/s.sqrt(2),0],[0,0,1]])
    return s.simplify(basis.T * s.kronecker_product(A,A) * basis)


def representation():
    A = s.Matrix(2,2,s.symbols("a b c d"))
    J = s.Matrix([[0,1],[-1,0]])
    G = symmetric_square(J)
    U = symmetric_square(A)
    check(G == s.Matrix([[0,0,1],[0,-1,0],[1,0,0]]))
    equal(symmetric_square(-A), U)
    equal(U.T*G*U, A.det()**2*G)
    equal(U*G*U.T, A.det()**2*G)
    check(G.det() == 1 and G**2 == s.eye(3))
    check(s.expand(U.det()-A.det()**3) == 0)
    equal(symmetric_square(-s.eye(2)),s.eye(3))
    # Intertwiner from the ordered real Pauli frame to symmetric tensors.
    # R uses the adjugate so every checked relation is polynomial in A.
    sigma = [s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
    q = 1/s.sqrt(2)
    T = s.Matrix([[-s.I*q,-q,0],[0,0,s.I],[s.I*q,-q,0]])
    for j in range(3):
        B = s.I*q*sigma[j]*J
        equal(T[:,j],s.Matrix([B[0,0],s.sqrt(2)*B[0,1],B[1,1]]))
    R = s.Matrix(3,3,lambda j,k:(sigma[j]*A*sigma[k]*A.adjugate()).trace()/2)
    equal(T.H*T,s.eye(3))
    equal(T.T*G*T,s.eye(3))
    equal(U*T,T*R)
    check(T.det()==1)
    # Donor characters 2 and 4 are units mod 5. No pair sums to zero.
    for p in (2,4):
        check(len({(i*p)%5 for i in range(5)}) == 5)
        check(all((p+q)%5 for q in (2,4)))
    # Original gauge-congruence direction and reverse direction agree here.
    city_p = sum((Fraction(-8,5),Fraction(2,5)))
    city_l = sum((Fraction(-2,2),Fraction(2,2)))
    check(city_p == Fraction(-6,5) and city_l == 0)
    return {"bilinear_rank":G.rank(), "oriented_intertwiner_det":int(T.det()), "generic_polynomial_tests":True,
            "frozen_City_zCore_trace_in_units_of_pi":str(city_p),
            "new_City_zCore_trace_in_units_of_pi":str(city_l)}


def toron():
    # Common side 2 (More 1), each constant fundamental hop is diag(exp(i*pi/4),exp(-i*pi/4)).
    # A wrap-only sign leaves elementary loops flat. Compute all 16 choices.
    q = (1+s.I)/s.sqrt(2)
    step = s.diag(q,s.conjugate(q))
    check(s.simplify(step.det()) == 1)
    equal(step.conjugate().T*step, s.eye(2))
    H = s.simplify(step**2)
    check(H == s.diag(s.I,-s.I))
    check(symmetric_square(H) == s.diag(-1,1,-1))
    hats = list(itertools.product([1,-1], repeat=4))
    for u in hats:
        for z in u:
            equal(symmetric_square(z*step),symmetric_square(step))
            equal(-symmetric_square(z*H),s.diag(1,-1,1))  # one AP cut per axis
    # BZ.scale is s_min(D)^2 on a momentum block. The spin multiplicity is four.
    zero_slots = 0
    neutral_sq = (1+3/s.sqrt(13))/2
    for color in range(3):
        for mode in itertools.product([0,1],repeat=4):
            p = [s.pi*(k + (s.Rational(1,2) if color == 1 else 0)) for k in mode]
            b = -1+sum(1-s.cos(x) for x in p)
            wave2 = b**2+sum(s.sin(x)**2 for x in p)
            check(wave2 >= 1)
            scale = s.simplify((1+b/s.sqrt(wave2))/2)
            if color == 1:
                check(s.simplify(scale-neutral_sq) == 0)
            else:
                check(scale == (1 if any(mode) else 0))
            zero_slots += 4*int(scale == 0)
    check(zero_slots == 8)
    return {"common_even_side":2, "four_axis_sign_changes":len(hats), "kernel_dimension":zero_slots,
            "vacuum_mass_order_at_this_field":zero_slots//2,
            "neutral_squared_singular_value":str(neutral_sq)}


def bank():
    # N=2, More N=4, L=period=2. Each symbol is (flag,center).
    pts = tuple(itertools.product(range(2),repeat=3))
    letters = tuple(itertools.product((False,True),range(2)))
    fibers = Counter()
    unif = 0
    for b in itertools.product(letters, repeat=len(pts)):
        pivot = b[0][1]
        rep = tuple((v,t^pivot) for v,t in b)
        check(rep[0][1] == 0)
        check(tuple((v,t^pivot) for v,t in rep)==b)
        fibers[rep] += 1
        pure = all((not v and t==pivot) for v,t in b)
        check(pure == all(not v and t==0 for v,t in rep))
        unif += int(pure)
    check(set(fibers.values()) == {2} and unif == 2)
    check(len(fibers)*2 == 4**8 == 65536 < 10**8)
    return {"points":len(pts), "actual":2*len(fibers), "claimed":10**8,
            "uniform":unif,"residual_fibers":len(fibers)}


def comparison():
    # Write c=1-u. The two original rejected sets have different masses.
    u = s.symbols("u",nonnegative=True)
    c = 1-u
    old_A = (2-c)/c
    old_B = 1/c
    grouped = (2-2*c)/(2*c)
    check(s.cancel(old_A-1-2*u/c)==0 and s.cancel(old_B-1-u/c)==0)
    check(s.cancel(grouped-u/c)==0)
    # Fully general coefficients, with no equality or positivity assumption.
    f0,f1,h0,h1,v = s.symbols("f0 f1 h0 h1 other")
    full = c*(f0+f1)+u*(h0+h1)+v
    prior = c*(f0+(c*f1+u*(h0+h1)+v)/c)
    paired = 2*c*((f0+f1)/2+(u*(h0+h1)+v)/(2*c))
    check(s.cancel(full-prior)==0 and s.cancel(full-paired)==0)
    # Test the small support table of the two relative classes.
    m = s.symbols("m")
    for a,b in ((0,0),(m,0),(0,m)):
        check(2*(a+b) in (0,2*m))
    return {"BProof_zero_bias":"(2-c)/c","BPress_zero_pay":"1/c",
            "grouped_uniform_tag_residual":"(1-c)/c","recombination":"exact"}


if __name__ == "__main__":
    print(json.dumps({"sympy":s.__version__, "representation":representation(),
          "toron":toron(),"bank":bank(),"prices":comparison()},indent=2))
