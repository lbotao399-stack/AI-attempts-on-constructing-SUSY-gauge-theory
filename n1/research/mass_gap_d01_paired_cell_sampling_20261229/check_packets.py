"""Double visits, signed complete pairs, and the two independent lists."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import runpy


env = runpy.run_path(str(Path(__file__).with_name("pair_model.py")))
Native = env["Native"]
partner = env["partner"]
splits = env["pair_subsets"]
require = env["require"]
rng = random.Random(314593)
counts = Counter()


def compare(law, double, single):
    prefix = tuple(r for a in double for r in (a, partner(a)))
    left = sum(law.word(prefix + rows) ** 2
               for rows in product(*((a, partner(a)) for a in single)))
    right = sum(law.mass(double + part) * law.mass(double + rest)
                for part, rest in splits(single))
    require(left == right, (law.k, double, single, left, right))
    counts["identities"] += 1
    if left:
        counts["positive"] += 1
        if double:
            counts["double"] += 1
            bad = sum(law.mass(part) * law.mass(rest)
                      for part, rest in splits(single + double))
            counts["wrong_degree"] += int(left != bad)
        if law.dummies:
            counts["kernel"] += 1


for kp, km in ((0, 0), (1, 1), (2, 0), (0, 2), (1, 0), (0, 1)):
    for heights in ((1, 1, 4), (1, 4, 8, 9)):
        law = Native(kp, km, heights)
        for d in range(4):
            for n in range(0, 9 - 2*d, 2):
                for _ in range(16):
                    nd = n//2 + d + kp - km
                    if not 0 <= nd <= n + 2*d:
                        continue
                    signs = rng.choices((-1, 1), k=d)
                    plus = nd - 2 * signs.count(1)
                    if not 0 <= plus <= n:
                        plus = rng.randrange(n+1)
                    ss = [1] * plus + [-1] * (n - plus)
                    rng.shuffle(ss)
                    compare(law, tuple(law.row(s, rng) for s in signs),
                            tuple(law.row(s, rng) for s in ss))


# A full paired orthonormal frame sum is unchanged after a local
# rotation. These integer frames have norm 5. Rotation mixes slot
# and partner, so equality needs the full quaternion frame.
for kp, km in ((0, 0), (1, 1), (2, 0), (0, 2)):
    law = Native(kp, km, (1, 3, 7))
    for sign in (-1, 1):
        length = len(law.labels[sign])
        def row(a, b):
            return (sign, (a, 0, 0, b) + (0,) * (length-4))

        before = [row(5, 0), row(0, 5)]
        after = [row(3, 4), row(-4, 3)]
        for _ in range(32):
            rest = tuple(law.row(s, rng) for s in
                         [1] * (kp+1-int(sign == 1)) + [-1] * (km+1-int(sign == -1)))
            one = [law.mass(rest + (a,)) for a in before]
            two = [law.mass(rest + (a,)) for a in after]
            require(sum(one) == sum(two) and max(two) <= sum(one), (one, two))
            counts["rotations"] += 1
            counts["nonconstant"] += int(one != two)


# Each shared cell occurs on both lists. Counting an unoccupied cell
# would break injectivity. The extra single mark is not a cell.
for nd in range(4):
    for ns in range(6):
        for part, rest in splits(tuple(range(nd, nd + ns))):
            left = tuple(range(nd)) + part
            right = tuple(range(nd)) + rest
            joint = {}
            for z in product(range(3), repeat=nd+ns):
                key = tuple(z[i] for i in left), tuple(z[i] for i in right)
                require(key not in joint, (nd, ns, left, key))
                joint[key] = z
            a = {i: rng.randrange(19) for i, _ in joint}
            b = {j: rng.randrange(19) for _, j in joint}
            require(sum(a[i]*b[j] for i, j in joint) <= sum(a.values())*sum(b.values()),
                    (nd, ns, part))
            require(len(left)+len(right) == 2*nd+ns, "power count")
            counts["assignments"] += len(joint)

for key in ("positive", "double", "wrong_degree", "kernel", "nonconstant"):
    require(counts[key] > 10, (key, counts))
print("PASS", dict(counts))
