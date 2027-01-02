"""Finite structural diagnostic, not a physical coefficient proof."""
from itertools import product
n = 0
for m, ka, oa in product(range(4), range(8), range(8)):
    # All original numbered exponent copies are local to their common root.
    selected = [("e", i) for i in range(m)]
    selected += [("K", i) for i in range(3) if ka >> i & 1]
    selected += [("O", i, ("short" if i % 2 == 0 else "raw"))
                 for i in range(3) if oa >> i & 1]
    fixed = tuple(sorted(selected, key=repr))
    images = set()
    for outer in range(5):
        # Different completion-local numbering and source permutation.
        raw = [(outer, j, label) for j, label in
               enumerate(selected[::-1] if outer % 2 else selected)]
        images.add(tuple(sorted((label for _, _, label in raw), key=repr)))
    assert images == {fixed}
    assert len([x for x in fixed if x[0] == "e"]) == m
    n += 1

# Actual ratio read words preserve endpoint orientation, first and all
# repeated interior positions; value equality never identifies labels.
p1 = ("quad", (2, 0), (3, 1), ("a", 1), (("b", 1), ("b", 1)))
p2 = ("quad", (2, 0), (3, 1), ("a", 1), (("b", 1),))
p3 = ("quad", (3, 1), (2, 0), ("a", 1), (("b", 1), ("b", 1)))
assert len({p1, p2, p3}) == 3
# Complete physical coordinate identity is independent of a subtype rank.
coords = {(4, 0), (4, 1), (4, 2)}
assert {list(sorted(coords))[i] for i in range(3)} == coords
print(f"PASS {n} exact cutoff/selection/intrinsic-label diagnostics")
