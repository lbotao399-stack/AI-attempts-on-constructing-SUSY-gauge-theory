from itertools import permutations, product
for n in range(1,9):
    # All lift components are valMinAbs with interval (-n/2,n/2].
    lift=lambda k:k if 2*k<=n else k-n
    center=tuple(lift(k) for k in range(n))
    # Signed permutations of the Cartesian product reduce to independently signed component set.
    porch1={s*k for s in (-1,1) for k in center}
    assert {k for k in porch1 if k % n == 0}=={0}
    for x in center:
        for s in (-1,1):
            assert (s*x)%n==(s*(x%n))%n
    assert 0 in porch1
# Exact signed pair count in actual fixed 12x12 J spin pairing and color pairing.
# Any signed permutation skew spinJ tensor real symmetric 3x3 signed permutation produces 6 unordered pairs.
spin=[1,0,3,2]
for color in permutations(range(3)):
    if any(color[color[k]]!=k for k in range(3)): continue
    pairs={(3*i+a,3*spin[i]+color[a]) for i in range(4) for a in range(3)}
    assert len(pairs)==12
    assert len({tuple(sorted(x)) for x in pairs})==6
    assert all(i!=j for i,j in pairs)
print('exact finite AP lift zero-fiber and signed skew-pair counts PASS')
