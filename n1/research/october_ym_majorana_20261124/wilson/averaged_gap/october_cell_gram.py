"""Second October blocking Gram at fixed shared site tags, with exact bond integration."""
from itertools import product

import numpy as np


def predictor_rotations(connectors, weights, predictor_cut):
    """Branch law on the original unit-quaternion connectors in one link frame.

    Arguments use the source patch weights. Floating-point runs near a branch
    boundary need a separate interval check to certify the comparison.
    """
    vectors = np.asarray(connectors, dtype=float)
    weights = np.asarray(weights, dtype=float)
    if (vectors.shape != (len(weights), 4) or not np.all(weights >= 0)
            or not np.isclose(weights.sum(), 1, atol=1e-12, rtol=0)
            or not np.allclose((vectors*vectors).sum(axis=1), 1, atol=1e-12, rtol=0)):
        raise ValueError("Expected normalized patch weights and unit quaternion connectors")
    mean = weights @ vectors
    length = np.linalg.norm(mean)
    if 1-length < predictor_cut:
        if length == 0:
            raise ValueError("The minimizing branch requires a unique minimizer")
        vectors, weights = [mean/length], [1.]

    def rotation(q):
        w, x, y, z = q
        skew = np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]])
        return np.eye(3)+2*(w*skew+skew@skew)

    return [(weight, rotation(q)) for weight, q in zip(weights, vectors) if weight]


def bond_moments(predictors, spin_one, spin_two, inverse=False, thermal=1):
    """Mean of R and mark A -> E[R.T A R] for the oriented link of T_v."""
    b, d = spin_one, spin_two
    if thermal not in (-1, 1):
        raise ValueError("Expected the original thermal sign")
    def twirl(a):
        scalar = np.eye(3)*np.trace(a)/3
        return scalar + b*(a-a.T)/2 + d*((a+a.T)/2-scalar)

    mean = sum(w*(p.T if inverse else p) for w, p in predictors)
    def second(a):
        if inverse:
            return twirl(sum(w*(p@a@p.T) for w,p in predictors))
        averaged = twirl(a)
        return sum(w*(p.T@averaged@p) for w,p in predictors)
    return thermal*b*mean, second


def cell_gram(bonds):
    """Return the lexicographically identified cell and its 243 by 243 color Gram.

    bonds(parent, child) gives the two moments of the signed transporter from
    child to parent. Keep the same site frame at every incidence in this call.
    """
    sites = sorted(product((-1,0,1), repeat=4), key=lambda v: (sum(map(abs,v)),v))
    index = {v:i for i,v in enumerate(sites)}
    gram = np.zeros((81,3,81,3))
    gram[0,:,0,:] = np.eye(3)
    for j, child in enumerate(sites[1:],1):
        parents = []
        for axis, coordinate in enumerate(child):
            if coordinate:
                parent = child[:axis]+(0,)+child[axis+1:]
                first, second = bonds(parent, child)
                parents.append((index[parent], first, second))
        k = len(parents)
        # Distinct vertices of equal depth also have disjoint last bonds.
        for i, first, _ in parents:
            gram[:j,:,j,:] += gram[:j,:,i,:] @ first / k
        gram[j,:,:j,:] = gram[:j,:,j,:].transpose(2,0,1)
        for i, first, second in parents:
            gram[j,:,j,:] += second(gram[i,:,i,:])/k**2
            for h, other, _ in parents:
                if h != i:
                    gram[j,:,j,:] += first.T@gram[i,:,h,:]@other/k**2
    return sites, gram.reshape((243,243))/81


if __name__ == "__main__":
    from fractions import Fraction
    from math import factorial
    from certify_bloch_gap import bessel_bounds

    identity = [(1., np.eye(3))]
    for z in (Fraction(0), Fraction(91,25), Fraction(37,10)):
        if z:
            one = bessel_bounds(1,z)
            b = float(bessel_bounds(3,z)[0]/one[1])
            d = float(bessel_bounds(5,z)[0]/one[1])
        else:
            b = d = 0.
        sites, gram = cell_gram(lambda parent, child: bond_moments(identity,b,d))
        colored = gram.reshape((81,3,81,3))
        scalar = colored[:,0,:,0]
        assert np.max(np.abs(gram-np.kron(scalar,np.eye(3)))) < 5e-15
        if not z:
            expected = np.diag([1/(81*factorial(sum(map(abs,v)))) for v in sites])
            np.testing.assert_allclose(scalar, expected, rtol=0, atol=5e-18)
        print(f"z={z}, smallest cell Gram eigenvalue={np.linalg.eigvalsh(scalar)[0]:.12g}")

    axes = np.array([[1,0,0,0], [0,1,0,0], [0,0,1,0]], dtype=float)
    weights = np.array([1/3]*3)
    best = predictor_rotations(axes,weights,3/5)
    fallback = predictor_rotations(axes,weights,1/3)
    assert len(best)==1 and len(fallback)==3
    def coupled(parent, child):
        j = next(i for i in range(4) if parent[i]!=child[i])
        return bond_moments(fallback if sum(parent)%2 else best, 1/3, 3/5,
                            inverse=child[j]<0, thermal=-1 if j==0 and child[j]<0 else 1)
    _, gram = cell_gram(coupled)
    assert np.max(np.abs(gram-gram.T)) < 5e-15
    lower = (1-(1/3)**2)**2 / (1944*(1+np.sqrt(8)/3)**2)
    assert np.linalg.eigvalsh(gram)[0] > lower
    print("Both predictor branches, all oriented bonds and the uniform covariance bound passed.")
