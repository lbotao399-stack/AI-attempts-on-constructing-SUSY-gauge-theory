#!/usr/bin/env python3
"""Exact declared matrix checks; not a Wilson gauge-integral simulation."""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as s


HERE = Path(__file__).resolve().parent
CHECKS = []


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    CHECKS.append(name)


def equal(name, left, right):
    if isinstance(left, s.MatrixBase):
        check(name, left == right or (left-right).applyfunc(s.expand) == s.zeros(*left.shape))
    else:
        check(name, s.expand(left-right) == 0)


def adj(matrix):
    return matrix.conjugate().T


def fermions(modes):
    result = []
    for mode in range(modes):
        matrix = s.zeros(1 << modes)
        for occupied in range(1 << modes):
            if occupied & (1 << mode):
                matrix[occupied ^ (1 << mode), occupied] = (
                    -1 if (occupied & ((1 << mode)-1)).bit_count() % 2 else 1)
        result.append(matrix)
    return result


def density(modes, roots, pairing):
    c = fermions(modes)
    dimension = 1 << modes
    parameter = s.Symbol("m", real=True)
    G = s.diag(*[
        s.prod(roots[j]**2 + parameter for j in range(modes)
               if not (occupied & (1 << j)))
        for occupied in range(dimension)])
    G0 = G.subs(parameter, 0)
    G1 = G.diff(parameter).subs(parameter, 0)
    root = s.diag(*[
        s.prod(roots[j] for j in range(modes)
               if not (occupied & (1 << j)))
        for occupied in range(dimension)])
    root1 = s.diag(*[G1[j,j] / (2*root[j,j]) for j in range(dimension)])
    exponent = s.zeros(dimension)
    for i,j,value in pairing:
        exponent -= value*c[i]*c[j]
    E = s.eye(dimension)
    term = s.eye(dimension)
    for degree in range(1, modes//2 + 1):
        term = term*exponent / degree
        E += term
    equal("nilpotent pairing exponential terminates modes="+str(modes),
          term*exponent, s.zeros(dimension))
    L = [E*root, E*root1]
    F = [E*G0*adj(E), E*G1*adj(E)]
    hole = s.trace(s.diag(*[1/(x*x) for x in roots]))*s.eye(dimension)
    for j in range(modes):
        hole -= adj(c[j])*c[j]/roots[j]**2
    equal("whole G square root value modes="+str(modes), root*root, G0)
    equal("whole G square root derivative modes="+str(modes),
          root1*root+root*root1, G1)
    equal("whole nonpositive factor derivative modes="+str(modes),
          L[1], L[0]*hole/2)
    equal("complete F derivative modes="+str(modes),
          L[1]*adj(L[0])+L[0]*adj(L[1]), F[1])
    check("every occupation retained modes="+str(modes),
          all(G0[j,j] > 0 for j in range(dimension)))
    check("bounded centered hole operator modes="+str(modes),
          all(-s.Rational(modes,4) <= hole[j,j]/2-s.Rational(modes,4)
              <= s.Rational(modes,4) for j in range(dimension)))
    return c, L, F, hole


def source_pins():
    registry = json.loads((HERE / "source_registry.json").read_text())
    for row in registry["sources"]:
        data = (HERE / row["local_path"]).read_bytes()
        check("source byte count: "+row["local_path"], len(data) == row["bytes"])
        check("source SHA256: "+row["local_path"],
              hashlib.sha256(data).hexdigest() == row["sha256"])
        check("source Git blob: "+row["local_path"],
              hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
              == row["git_blob"])
    return len(registry["sources"])


def complete_six_mode():
    roots = list(map(s.Rational, (1,2,1,2,1,2)))
    pairing = [(0,1,s.Rational(2,3)), (2,3,s.I/2),
               (4,5,(3+4*s.I)/10), (0,3,s.Rational(1,5))]
    c,L,F,hole = density(6, roots, pairing)
    identity = s.eye(64)
    for i in range(6):
        for j in range(6):
            equal("full six-mode CAR mixed "+str((i,j)),
                  c[i]*adj(c[j])+adj(c[j])*c[i], identity if i == j else s.zeros(64))
            equal("full six-mode CAR unbarred "+str((i,j)),
                  c[i]*c[j]+c[j]*c[i], s.zeros(64))
    check("pairing does not commute with uniform-mass hole operator",
          L[0]*hole != hole*L[0])
    words = [identity]
    for subset in range(1,64):
        value = identity
        for mode in range(6):
            if subset & (1 << mode):
                value = value*c[mode]
        words.append(value)
    # All 64 annihilation degrees plus all 64 mixed complementary words.
    # These are exact rational/complex identities on all 64 Fock states.
    checked = 0
    for subset in range(64):
        for right in (0,63^subset):
            I,J = words[subset],words[right]
            scaled_I = I / s.prod(roots[j] for j in range(6) if subset & (1<<j))
            scaled_J = J / s.prod(roots[j] for j in range(6) if right & (1<<j))
            # J is in adjoint order here, as explicitly declared.
            raw = I*F[0]*adj(J)
            mark = I*(F[1]-3*F[0])*adj(J)
            equal("complete coherent value "+str((subset,right)),
                  raw, L[0]*scaled_I*adj(scaled_J)*adj(L[0]))
            equal("complete coherent centered middle mark "+str((subset,right)),
                  mark, L[0]*scaled_I*(hole-3*identity)*adj(scaled_J)*adj(L[0]))
            checked += 1
    # Both actual coincident orders remain, including the identity contact.
    for mode in range(6):
        d = c[mode]/roots[mode]
        equal("coincident contact all six modes "+str(mode),
              -d*adj(d)-adj(d)*d, -identity/roots[mode]**2)
    negative = s.expand(s.trace(adj(F[1])*F[1]))
    check("freezing the density square root loses actual mass derivative", negative > 0)
    return {"modes":6,"fock_dimension":64,
            "checked_coherent_word_pairs":checked,
            "all_occupation_degrees":list(range(7)),
            "arithmetic":"exact rational complex numbers",
            "frozen_square_root_negative_control_squared_norm":str(negative)}


def const(matrix):
    return [matrix,s.zeros(*matrix.shape)]


def multiply(left,right):
    return [(left[0]*right[0]).applyfunc(s.expand),
            (left[1]*right[0]+left[0]*right[1]).applyfunc(s.expand)]


def dagger(jet):
    return list(map(adj,jet))


def scale(value,jet):
    return [value*matrix for matrix in jet]


def add(left,right):
    return [left[0]+right[0],left[1]+right[1]]


def power(jet,n):
    result = const(s.eye(jet[0].rows))
    for unused in range(n):
        result = multiply(result,jet)
    return result


def inner(left,right):
    return s.expand(sum(s.re(s.trace(adj(x)*y)) for x,y in zip(left,right)))


def column_add(left,right,factor=1):
    return [x+factor*y for x,y in zip(left,right)]


def column_scale(factor,column):
    return [factor*x for x in column]


def nonnegative_sqrt_sum_bound(square,a,b):
    """Check sqrt(square) <= sqrt(a)+sqrt(b) exactly over rationals."""
    if square <= a+b:
        return True
    return (square-a-b)**2 <= 4*a*b


def thermal_fixture():
    two = fermions(2)
    fixture = [density(2,[s.Rational(3,2),s.Rational(5,4)],[(0,1,s.Rational(2,3))]),
               density(2,[s.Rational(4,3),s.Rational(7,5)],[(0,1,s.I/2)])]
    L = [s.diag(fixture[0][1][d],fixture[1][1][d]) for d in range(2)]
    F = [s.diag(fixture[0][2][d],fixture[1][2][d]) for d in range(2)]
    halfK = s.kronecker_product(s.Matrix([[s.Rational(1,2),s.Rational(1,4)],
                                         [s.Rational(1,4),s.Rational(1,2)]]),s.eye(4))
    K = halfK*halfK
    half = multiply(dagger(L),const(halfK))
    T = multiply(half,dagger(half))
    hole = s.diag(fixture[0][3],fixture[1][3])
    equal("full moving transfer anticommutator",T[1],(hole*T[0]+T[0]*hole)/2)
    check("noncommuting actual transfer mass mark",T[0]*T[1] != T[1]*T[0])
    check("positive full kinetic fixture",all(v>0 for v in K.eigenvals()))
    operators = [s.diag(two[j],two[j]) for j in range(2)]
    source1 = multiply(const(operators[0]),F)
    source2 = multiply(const(operators[1]),F)
    complete_chi = [source1,source2,scale(-1,dagger(source2)),dagger(source1)]
    other1 = add(scale(2,source1),scale(s.I,source2))
    other2 = add(source1,scale(-1,source2))
    complete_S = [other1,other2,dagger(other2),scale(-1,dagger(other1))]
    def two_step(column):
        return [multiply(multiply(multiply(multiply(dagger(L),const(K)),entry),const(K)),L)
                for entry in column]
    chi2,S2 = two_step(complete_chi),two_step(complete_S)
    gamma = [1,1,-1,-1]
    reflected = [(3,1),(2,-1),(1,-1),(0,1)]
    for a,(b,sign) in enumerate(reflected):
        for derivative in (0,1):
            equal("full four-spinor chi adjoint "+str((a,derivative)),
                  adj(chi2[a][derivative]),sign*chi2[b][derivative])
            equal("full four-spinor S adjoint "+str((a,derivative)),
                  adj(S2[a][derivative]),-sign*S2[b][derivative])
    T2 = power(T,2)
    chi4 = [multiply(multiply(T,a),T) for a in chi2]
    divS = [scale(s.Rational(1,2),add(multiply(T2,a),scale(-1,multiply(a,T2)))) for a in S2]
    T02 = [scale(s.Rational(1,2),add(scale(gamma[a],chi2[a]),scale(-1,S2[a]))) for a in range(4)]
    divT = [scale(s.Rational(1,2),add(multiply(T2,a),scale(-1,multiply(a,T2)))) for a in T02]
    for a,(b,sign) in enumerate(reflected):
        for derivative in (0,1):
            equal("complete centered-current adjoint "+str((a,derivative)),
                  adj(divS[a][derivative]),sign*divS[b][derivative])
    # An exact, deliberately coarse Schur majorant for this finite fixture.
    # Every 4-by-4 density is bounded by16I. Source column coefficient norm
    # is at most16. Four density steps then cost16^4; all gauge weights <=1.
    for index,item in enumerate(fixture):
        check("fixture full density upper bound "+str(index),
              all(value>=0 for value in (16*s.eye(4)-item[2][0]).eigenvals()))
    source_majorant = s.Integer(16)**5
    centered_half_price = s.Rational(1,2)  # two modes, x=1: q/(4x).
    all_powers = [power(T,n) for n in range(22)]
    def factor(n):
        return all_powers[n//2] if n%2 == 0 else multiply(all_powers[n//2],half)
    for n in range(1,12):
        f = factor(n)
        equal("integer full factor identity n="+str(n),f[0]*adj(f[0]),all_powers[n][0])
        equal("integer full factor derivative n="+str(n),
              f[1]*adj(f[0])+f[0]*adj(f[1]),all_powers[n][1])
        centered = f[1]-n*centered_half_price*f[0]
        check("exact centered factor Schatten2 bound n="+str(n),
              s.trace(adj(centered)*centered) <= (n*centered_half_price)**2*s.trace(all_powers[n][0]))
    kinetic_half = multiply(const(halfK),L)
    kinetic_T = multiply(kinetic_half,dagger(kinetic_half))
    kinetic_powers = [power(kinetic_T,n) for n in range(22)]
    vacuum = s.Matrix([1,0,0,0,1,0,0,0])
    trial_value = s.expand((adj(vacuum)*kinetic_T[0]*vacuum)[0]/2)
    check("full vacuum trial lower bound retains complete density",trial_value >= s.Rational(9,16))
    check("complete trace upper bound from full density",s.trace(T[0]) <= 40)
    receipts = []
    for N,t in ((15,5),(16,6),(16,7),(21,7)):
        p,q = t-4,N-t-4
        def column(source):
            jets = [multiply(multiply(dagger(factor(p)),a),factor(q)) for a in source]
            return [[jet[d] for jet in jets] for d in (0,1)]
        chi = column(chi4)
        denom = inner(chi[0],chi[0])
        check("positive complete chi norm "+str((N,t)),denom > 0)
        scalar = inner(chi[0],chi[1])/denom
        derivative_chi = column_add(chi[1],chi[0],-scalar)
        equal("real radial cancellation "+str((N,t)),inner(chi[0],derivative_chi),0)
        centered_chi = column_add(chi[1],chi[0],-N*centered_half_price)
        equal("normalized chi full Gram identity "+str((N,t)),
              inner(derivative_chi,derivative_chi)/denom,
              inner(centered_chi,centered_chi)/denom
              -(scalar-N*centered_half_price)**2)
        Zshort = s.trace(all_powers[N-8][0])
        check("exact short-period trace-ratio bound "+str((N,t)),
              Zshort/s.trace(all_powers[N][0]) <= s.trace(T[0])/trial_value**9)
        bound_square = (N*centered_half_price)**2*source_majorant**2*Zshort
        check("complete chi column centered bound "+str((N,t)),
              inner(centered_chi,centered_chi) <= bound_square)
        check("normalized chi derivative bound "+str((N,t)),
              inner(derivative_chi,derivative_chi) <= bound_square)
        for name,source in (("divS",divS),("divT",divT)):
            phi = column(source)
            centered_phi = column_add(phi[1],phi[0],-N*centered_half_price)
            check("complete source column centered bound "+name+str((N,t)),
                  inner(centered_phi,centered_phi) <= bound_square)
            derivative_phi = column_add(phi[1],phi[0],-scalar)
            gamma_chi = [gamma[a]*chi[0][a] for a in range(4)]
            gamma_derivative = [gamma[a]*derivative_chi[a] for a in range(4)]
            gram = lambda a,b: inner(a,b)/denom
            r,mixed,gmixed = gram(chi[0],gamma_chi),gram(chi[0],phi[0]),gram(gamma_chi,phi[0])
            rprime = 2*gram(derivative_chi,gamma_chi)
            mprime = gram(derivative_chi,phi[0])+gram(chi[0],derivative_phi)
            gprime = gram(gamma_derivative,phi[0])+gram(gamma_chi,derivative_phi)
            determinant = r*mixed-gmixed
            response = rprime*mixed+r*mprime-gprime
            value_gamma = 1-r*r
            value_phi = gram(phi[0],phi[0])-mixed*mixed
            mark_phi = (gram(derivative_chi,derivative_chi)*gram(phi[0],phi[0])
                        +gram(derivative_phi,derivative_phi)
                        -gram(derivative_chi,phi[0])**2
                        -gram(chi[0],derivative_phi)**2
                        -2*gram(derivative_chi,derivative_phi)*mixed)
            mark_gamma = (2*gram(derivative_chi,derivative_chi)
                          -2*gram(derivative_chi,gamma_chi)**2
                          -2*r*gram(derivative_chi,gamma_derivative))
            check("full value and first-mark Gram positivity "+name+str((N,t)),
                  min(value_gamma,value_phi,mark_phi,mark_gamma) >= 0)
            check("complete connected response inequality "+name+str((N,t)),
                  nonnegative_sqrt_sum_bound(response**2,value_gamma*mark_phi,value_phi*mark_gamma))
            check("exact Clifford first-mark factor2 "+name+str((N,t)),
                  mark_gamma <= 4*gram(derivative_chi,derivative_chi))
            # Complete mass-dependent scalar normalization cancels.
            scale_mark = s.Rational(7,3)*N/2
            rescaled_derivative = column_add(column_add(phi[1],phi[0],scale_mark),
                                            phi[0],-(scalar+scale_mark))
            for a in range(4):
                equal("full scalar normalization cancellation "+name+str((N,t,a)),
                      rescaled_derivative[a],derivative_phi[a])
            # Parameter-dependent affine source cancellation, including mu'.
            mu,muprime = s.Rational(2,7),-s.Rational(3,5)
            mixed2 = mixed+mu
            gmixed2 = gmixed+mu*r
            mprime2 = mprime+muprime
            gprime2 = gprime+mu*rprime+muprime*r
            equal("complete affine determinant cancellation "+name+str((N,t)),
                  r*mixed2-gmixed2,determinant)
            equal("complete affine derivative cancellation "+name+str((N,t)),
                  rprime*mixed2+r*mprime2-gprime2,response)
            # Exact change between moving factor and kinetic representations.
            # Both boundary factors are differentiated; no polar factor is frozen.
            source5 = [multiply(multiply(kinetic_half,a),dagger(kinetic_half)) for a in source]
            for derivative in (0,1):
                original_trace = sum(s.trace(multiply(multiply(multiply(all_powers[q],dagger(a)),all_powers[p]),a)[derivative])
                                     for a in source)
                changed_trace = sum(s.trace(multiply(multiply(multiply(kinetic_powers[q-1],dagger(a)),kinetic_powers[p-1]),a)[derivative])
                                    for a in source5)
                equal("moving representation complete trace derivative "+name+str((N,t,derivative)),
                      original_trace,changed_trace)
            receipts.append({"N":N,"t":t,"source":name,
                             "determinant_nonzero":determinant != 0,
                             "response_nonzero":response != 0})
        check("omitting the original norm derivative is detected "+str((N,t)),scalar != 0)
    return {"gauge_labels":2,"coherent_modes":2,"states":8,
            "spinor_outputs":4,"thermal_cases":receipts,
            "scope":"Auxiliary full matrix fixture, not SU(2) gauge quadrature or a Wilson approximation."}


def response_counterexample():
    T = s.diag(1,s.Rational(1,4))
    mark = s.Matrix([[s.Rational(1,2),s.Rational(1,4)],
                     [s.Rational(1,4),s.Rational(1,8)]])
    A = s.Matrix([[0,1],[1,-1024]])
    value = s.trace(T**10*A*T**4*A)
    derivative = s.trace(sum((T**j*mark*T**(9-j) for j in range(10)),s.zeros(2))*A*T**4*A)
    derivative += s.trace(T**10*A*sum((T**j*mark*T**(3-j) for j in range(4)),s.zeros(2))*A)
    equal("relative-response negative control exact value",value,s.Rational(8193,1048576))
    equal("relative-response negative control exact derivative",derivative,-s.Rational(2739529,1048576))
    check("relative-response control has positive mark",all(v>=0 for v in mark.eigenvals()))
    check("relative-response control has mark below T",all(v>=0 for v in (T-mark).eigenvals()))
    check("relative-response shortcut fails",abs(derivative)>14*value)
    fullT = s.diag(T,T)
    fullmark = s.diag(mark,mark)
    fullA = s.zeros(4)
    fullA[:2,2:] = A
    fullA[2:,:2] = A
    fullvalue = s.trace(fullT**10*fullA*fullT**4*fullA)
    fullresponse = s.trace(sum((fullT**j*fullmark*fullT**(9-j) for j in range(10)),s.zeros(4))*fullA*fullT**4*fullA)
    fullresponse += s.trace(fullT**10*fullA*sum((fullT**j*fullmark*fullT**(3-j) for j in range(4)),s.zeros(4))*fullA)
    equal("complete parity-graded negative control value",fullvalue,2*value)
    equal("complete parity-graded negative control derivative",fullresponse,2*derivative)
    return {"two_state_value":str(value),"two_state_derivative":str(derivative),
            "four_state_value":str(fullvalue),"four_state_derivative":str(fullresponse)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    pins = source_pins()
    print("Checked imported byte pins.",flush=True)
    six = complete_six_mode()
    print("Checked the complete six-mode Fock fixture.",flush=True)
    thermal = thermal_fixture()
    print("Checked complete thermal source words and connected derivatives.",flush=True)
    negative = response_counterexample()
    certificate = {"schema_version":1,"scientific_parent":"7dba9ad120ce6151420eb2d4e7b653d873c5bbac",
                   "claim":"Exact auxiliary finite algebra supporting an analytic, explicitly nonuniform complete physical response bound.",
                   "source_files_checked":pins,"check_count":len(CHECKS),
                   "six_mode_fixture":six,"thermal_fixture":thermal,
                   "relative_response_negative_control":negative,"checks":CHECKS}
    target = HERE / "complete_current_mass_response_certificate.json"
    if args.check:
        check("certificate exact replay",json.loads(target.read_text()) == certificate)
        print("PASS: "+str(certificate["check_count"])+" declared exact checks; certificate unchanged.")
    else:
        target.write_text(json.dumps(certificate,indent=2,sort_keys=True)+"\n")
        print("PASS: "+str(certificate["check_count"])+" declared exact checks; certificate written.")


if __name__ == "__main__":
    main()
