"""Exact ranks and powers of the classical SQCD constant-mode integrals.

SU/U count pairs of quarks. O/Sp count individual complex fundamental
chirals. 'Sp' denotes USp(2*c). Odd counts there are algebra-only inputs.
The recursion does not use the closed flavor threshold formula.
"""
from functools import cache


def dim(kind, c):
    if c < 0:
        raise ValueError("negative size")
    if kind == "SU":
        return max(0, c*c-1)
    if kind == "U":
        return c*c
    if kind == "O":
        return c*(c-1)//2
    if kind == "Sp":
        return c*(2*c+1)
    raise ValueError("expected SU, U, O or Sp")


def ncol(kind, c, f):
    return (1 if kind == "O" else 2)*c*f


def pure(kind, c):
    """Powers from the center and small simple Lie algebras."""
    if kind == "O":
        return {2: (4, 0), 3: (0, 1), 4: (0, 2)}.get(c, (0, 0))
    if kind == "Sp":
        return 0, int(c == 1)
    if kind in ("U", "SU"):
        return 4*int(kind == "U" and c > 0), int(c == 2)
    raise ValueError(kind)


@cache
def partitions(total, largest=None):
    if total == 0:
        return ((),)
    if largest is None:
        largest = total
    return tuple((q,)+p for q in range(min(largest, total), 0, -1)
                 for p in partitions(total-q, q))


def blocks(kind, c, group=False):
    """Joint weights, optionally overcounting all nontrivial sign blocks.

    Group=True allows determinants or sign counts impossible on some groups.
    This only tests the upper bounds on the other holonomy charts.
    Group=False lists exactly the algebra possibilities.
    """
    for m in range(c):
        u = "U" if kind == "SU" else kind
        if kind in ("SU", "U"):
            for q in partitions(c-m):
                if kind == "SU" and len(q) == 1 and not group:
                    continue
                yield u, m, (), q
            continue
        step = 2 if kind == "O" else 1
        for t in range(c-m+1) if group else (0,):
            if (c-m-t) % step:
                continue
            for signs in partitions(t):
                for pairs in partitions((c-m-t)//step):
                    yield u, m, signs, pairs


def commuting(kind, c, f, group=False):
    d, n = dim(kind, c), ncol(kind, c, f)
    for u, m, signs, pairs in blocks(kind, c, group):
        s, n0 = dim(u, m), ncol(u, m, f)
        e, ell = power(u, m, f)
        for h, sizes in ((kind, signs), ("U", pairs)):
            for size in sizes:
                s += dim(h, size)
                x, y = pure(h, size)
                e += x
                ell += y
        if kind == "SU":
            s -= 1
            e -= 4
        yield (m, signs, pairs), (e-2*(d-s)-2*(n-n0), ell)


def matter(kind, c, f):
    d, n = dim(kind, c), ncol(kind, c, f)
    cost = 2 if kind == "Sp" else 1
    for r in range(1, min(c, f//cost)+1):
        j, remaining = c-r, f-cost*r
        b = d-dim(kind, j)
        e, ell = power(kind, j, remaining)
        singlets = n-b-ncol(kind, j, remaining)
        if singlets < 0:
            raise ArithmeticError("orbit too large")
        yield r, (e+2*singlets-4*b, ell)


def from_shell(score):
    if score is None or score[0] < 0:
        return 0, 0
    return score[0], score[1]+int(score[0] == 0)


@cache
def power(kind, c, f):
    if min(c, f) < 0 or not isinstance(c, int) or not isinstance(f, int):
        raise ValueError("use nonnegative integers")
    if dim(kind, c) == 0:
        return 2*ncol(kind, c, f), 0
    if f == 0:
        return pure(kind, c)
    scores = [v for _, v in commuting(kind, c, f)]
    scores.extend(v for _, v in matter(kind, c, f))
    return from_shell(max(scores, default=None))


if __name__ == "__main__":
    import argparse
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("kind", choices=["SU", "U", "O", "Sp"])
    args.add_argument("c", type=int)
    args.add_argument("f", type=int)
    args.add_argument("--scores", action="store_true")
    o = args.parse_args()
    result = power(o.kind, o.c, o.f)
    if o.scores and o.f and dim(o.kind, o.c):
        for t, v in commuting(o.kind, o.c, o.f):
            print("commuting", t, v)
        for t, v in matter(o.kind, o.c, o.f):
            print("support", t, v)
    print(f"power = {result[0]}, log degree = {result[1]}")
