"""Independent integer quadrature of the physical electric endpoint derivatives."""

from itertools import combinations, product
from fractions import Fraction
import json
import numpy as np


def mul(left, right):
    a, b, c, d = np.moveaxis(left, -1, 0)
    e, f, g, h = np.moveaxis(right, -1, 0)
    return np.stack((a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                     a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e), axis=-1)


def closed_faces():
    origin = (0, 0, 0)
    for mu, nu in combinations(range(3), 2):
        path = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
        for k in range(4):
            x = origin
            face = []
            for i, sign in path[k:] + path[:k]:
                y = tuple(v + (sign if r == i else 0) for r, v in enumerate(x))
                start, end = (x, y) if sign == 1 else (y, x)
                face.append((start, end, i, sign))
                x = y
            assert x == origin
            yield face


def integral():
    one = np.eye(4, dtype=np.int64)
    group = np.concatenate((one, -one))
    inverse_signs = np.array([1, -1, -1, -1])
    kernel = group @ group.T
    assert np.array_equal(group.T @ group, 2 * one)
    inputs = [group[idx] for idx in np.indices((8,)*4)]
    squared = 0
    count = 0
    derivative_links = {mu: [] for mu in range(3)}
    origin = (0, 0, 0)
    for face in closed_faces():
        for mu in {edge[2] for edge in face}:
            leafset = set((s, e) for s, e, _, _ in face)
            assert all(leafset - old for old in derivative_links[mu])
            derivative_links[mu].append(leafset)
            marked = [i for i, (s, e, axis, _) in enumerate(face)
                      if axis == mu and origin in (s, e)]
            assert len(marked) == 1
            marked = marked[0]
            columns = []
            for color in range(3):
                factors = []
                for idx, (s, e, _, sign) in enumerate(face):
                    link = inputs[idx]
                    if idx == marked:
                        # Twice the left (outgoing) or right (incoming) derivative.
                        link = mul(one[color+1], link) if s == origin else mul(link, one[color+1])
                    factors.append(link if sign == 1 else link * inverse_signs)
                result = factors[0]
                for q in factors[1:]:
                    result = mul(result, q)
                columns.append(result[..., 0])
            gradient = np.stack(columns, axis=-1)
            averaged = gradient
            for ax in range(4):
                averaged = np.moveaxis(np.tensordot(kernel, averaged, axes=(1, ax)), 0, ax)
            # Unnormalized Q8^4 convolution on the four spatial links.
            assert np.array_equal(averaged, (8//4)**4 * gradient)
            value = Fraction(int((gradient**2).sum()), 4 * 8**4)
            assert value == Fraction(3, 16)
            squared += value
            count += 1
    assert all(len(faces) == 8 for faces in derivative_links.values())
    assert count == 24 and squared == Fraction(9, 2)
    return dict(endpoint_terms=count, one_leaf=str(value), total=str(squared),
                beta_coefficients={u: str(-squared / 4**(4*u)) for u in (2,3,4)})


if __name__ == '__main__':
    print(json.dumps(integral(), indent=2))
