"""Exact Berezin whitening check with a singular two-kernel rough history."""

from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial


def mat_identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def mat_add(a, b):
    return [[x+y for x,y in zip(rowa, rowb)] for rowa,rowb in zip(a,b)]


def mat_scale(a, s):
    return [[s*x for x in row] for row in a]


def mat_mul(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def det(a):
    return sum(
        (-1)**sum(p[j] < p[i] for i in range(len(a)) for j in range(i+1,len(a)))
        * product(a[i][p[i]] for i in range(len(a)))
        for p in permutations(range(len(a)))
    )


def product(items):
    value = F(1)
    for x in items:
        value *= x
    return value


def add(a,b):
    result = a.copy()
    for key, coeff in b.items():
        result[key] = result.get(key, 0)+coeff
        if not result[key]:
            del result[key]
    return result


def scale(a,s):
    return {i:s*x for i,x in a.items() if s*x}


def sum_polys(items):
    result = {}
    for x in items:
        result = add(result, x)
    return result


ONE = {0: F(1)}


def multiply(a,b):
    result = {}
    for left,x in a.items():
        for right,y in b.items():
            if left & right:
                continue
            sign = (-1)**sum((right & ((1 << i)-1)).bit_count()
                             for i in range(left.bit_length()) if left >> i & 1)
            key = left | right
            result[key] = result.get(key, 0)+sign*x*y
    return {key: value for key,value in result.items() if value}


def exterior_exp(a):
    assert 0 not in a
    term = ONE
    acc = ONE
    for k in range(1, 8):
        term = scale(multiply(term, a), F(1,k))
        acc = add(acc, term)
    assert not multiply(term, a)
    return acc


def generator(i):
    return {1 << i: F(1)}


def paired(a, matrix, b):
    """a^T (matrix tensor C) b with ordered Grassmann multiplication."""
    return sum_polys(
        scale(add(multiply(a[2*i], b[2*j+1]),
                  scale(multiply(a[2*i+1], b[2*j]),-1)), matrix[i][j])
        for i in range(len(matrix)) for j in range(len(matrix[0]))
        if matrix[i][j]
    )


def apply_site(matrix,a):
    return [sum_polys(scale(a[2*j+s], row[j])
                      for j in range(len(row))) for row in matrix for s in range(2)]


def vector_add(a,b):
    return [add(x,y) for x,y in zip(a,b)]


def history(q):
    # r=(4,3)/5 is the two-site kernel of D. In the rough first
    # transport q=(3,-4)/5, the final pin cannot see that mode.
    r = (F(4,5),F(3,5))
    d = [[F(i==j)-r[i]*r[j] for j in range(2)] for i in range(2)]
    out = [[d[i][j]+q[i]*q[j] for j in range(2)]+[-q[i]] for i in range(2)]
    return out+[[-q[0], -q[1], F(2)]]


def polynomial_pair(ref, degree):
    lam = F(4)
    identity = mat_identity(3)
    residual = mat_add(identity,mat_scale(ref,-1/lam))
    powers = [identity]
    for _ in range(degree):
        powers.append(mat_mul(powers[-1], residual))
    whitening = mat_scale(identity,F(1,2))
    shift = mat_scale(identity,1/lam)
    for j,power in enumerate(powers[1:],1):
        whitening = mat_add(whitening,
                            mat_scale(power,F(comb(2*j,j),2*4**j)))
        if j < degree:
            shift = mat_add(shift,mat_scale(power,1/lam))
    return whitening,shift


def berezin(exponent):
    # Integrate all six internal coordinates, leaving the complete
    # external polynomial. The common orientation is fixed throughout.
    result = exterior_exp(exponent)
    return {i >> 6: x for i,x in result.items() if i & 63 == 63}


def main():
    psi = [generator(i) for i in range(6)]
    eta = [generator(i) for i in range(6,12)]
    terminal = [generator(12),generator(13)]
    jcurrent = [eta[1],scale(eta[0],-1),
                eta[3],scale(eta[2],-1),
                add(eta[5],terminal[0]),add(scale(eta[4],-1),terminal[1])]
    terminal_direct = scale(paired(terminal,[[F(1)]],terminal),F(-1,2))
    ident = mat_identity(3)
    ref = history((F(3,5),F(4,5)))
    rough = history((F(3,5),F(-4,5)))
    assert det(ref) and not det(rough)
    assert all(sum(a*b for a,b in zip(row,(F(4,5),F(3,5),F(0)))) == 0
               for row in rough)
    for degree in (1,2,3):
        p,r = polynomial_pair(ref,degree)
        assert det(p)
        p2 = mat_mul(p,p)
        pr = mat_mul(p,mat_add(ident,mat_scale(mat_mul(ref,r),-1)))
        residual = mat_add(mat_mul(ref,p2),mat_scale(ident,-1))
        external = mat_add(r,mat_scale(mat_mul(r,mat_mul(ref,r)),F(-1,2)))
        shifted = vector_add(apply_site(p,psi),apply_site(r,jcurrent))
        for label,d in (("reference",ref),("singular",rough)):
            raw = sum_polys([terminal_direct,scale(paired(psi,d,psi),F(-1,2)),
                             paired(jcurrent,ident,psi)])
            delta = mat_add(d,mat_scale(ref,-1))
            after = sum_polys([
                terminal_direct,
                scale(paired(psi,ident,psi),F(-1,2)),
                scale(paired(psi,residual,psi),F(-1,2)),
                paired(jcurrent,pr,psi),
                paired(jcurrent,external,jcurrent),
                scale(paired(shifted,delta,shifted),F(-1,2)),
            ])
            exact_substitution = sum_polys([
                terminal_direct,
                scale(paired(shifted,d,shifted),F(-1,2)),
                paired(jcurrent,ident,shifted)
            ])
            assert after == exact_substitution
            before_result = berezin(raw)
            after_result = berezin(after)
            assert before_result == scale(after_result,det(p)**-2)
            assert before_result != after_result  # missing Berezin Jacobian fails
            if label == "singular":
                assert 0 not in before_result
                assert abs(before_result[63]) == 1  # saturated six original sources
            else:
                assert before_result[0]
            count = sum(before_result.get(mask,0)!=0 for mask in range(256))
            print(f"degree {degree}, {label}: all 256 external masks agree ({count} nonzero)")
    print("Checked rational shift, finite residual decomposition and inverse-squared site Jacobian.")


if __name__ == "__main__":
    main()
