"""Integer height checks with compulsory zero saturations and a distinguished row."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import runpy


env = runpy.run_path(str(Path(__file__).with_name("pair_model.py")))
Native, require, project = (env[k] for k in ("Native", "require", "project"))
rng = random.Random(297001)
counts = Counter()
low = (0, 1)


def delete_matching(law, rows, live, choices, deleting, free):
    """Sum signed partial matchings, extracting at the first remaining choice."""
    if not choices:
        counts["terms"] += 1
        return law.word(tuple(rows[i] for i in live))
    i, rest = choices[0], choices[1:]
    # When reconstructing a word from high pairs, keep at most the
    # high partner of the mark. When deleting, allow every submatching.
    ans = 0
    if deleting or free:
        ans = delete_matching(law, rows, live, rest, deleting, False)
    for j in rest:
        weight = law.cross(rows[i], rows[j])
        if deleting:
            weight = law.cross(rows[i], rows[j], low) - weight
        if weight == 0:
            continue
        if (live.index(j)-live.index(i)) % 2 == 0:
            weight = -weight
        smaller = tuple(t for t in live if t not in (i, j))
        ans += weight * delete_matching(law, rows, smaller,
                                        tuple(t for t in rest if t != j), deleting, free)
    return ans


for kp, km in ((0, 0), (1, 1), (2, 0), (0, 2), (1, 0), (0, 1)):
    law = Native(kp, km, (1, 1, 4, 8))
    for n in (2, 4, 6):
        p = n // 2 + kp - km
        if not 1 <= p <= n:
            continue
        for _ in range(5):
            signs = [1] * (p-1) + [-1] * (n-p)
            rng.shuffle(signs)
            rows = tuple(law.row(s, rng) for s in [1]+signs)
            live = tuple(range(n))
            choices = live[1:]
            star = law.word(rows, low, True)
            got = delete_matching(law, rows, live, choices, True, False)
            require(got == star, ("deletion", law.k, got, star))
            counts["deletions"] += 1
            counts["mark_control"] += int(star != law.word(rows, low, True, True))
            projected = [{h: project(v, law.labels, h) for h in sorted(set(law.labels[v[0]]))}
                         for v in rows]
            raw = sumabs = sumabs_uncut = 0
            for cs in product(*projected[1:]):
                tail = tuple(projected[i+1][c] for i, c in enumerate(cs))
                uncut = law.word(rows[:1] + tail)
                sumabs_uncut += abs(uncut)
                raw += uncut
                candidates = [law.word((slot,) + tail) for slot in projected[0].values()]
                counts["tuples"] += len(candidates)
                require(sum(candidates) == uncut and sum(map(abs, candidates)) == abs(uncut),
                        ("unique missing height", law.k, cs, candidates))
                counts["nonzero"] += int(uncut != 0)
                if uncut and law.dummies:
                    counts["saturation"] += 1
                sumabs += sum(map(abs, candidates))
                highs = tuple(i+1 for i, c in enumerate(cs) if c not in low)
                full = rows[:1] + tail
                if len(highs) == 0 or (len(highs) == 1 and full[highs[0]][0] == -1):
                    require(law.word(full, low, True) == uncut, ("star", cs))
                    counts["target"] += 1
                    if len(highs) == 1 and uncut:
                        counts["high_partner"] += 1
                else:
                    # Parity fixes whether the one free position is used.
                    got = delete_matching(law, full, live, highs, False, len(highs) % 2 == 1)
                    require(got == uncut, ("high matching", law.k, cs, got, uncut))
                    counts["restorations"] += 1
                    counts["live_restorations"] += int(got != 0)
            require(raw == law.word(rows) and sumabs == sumabs_uncut, ("total", law.k))
            counts["cancellation"] += int(abs(raw) < sumabs)
for key in ("saturation", "high_partner", "live_restorations", "mark_control", "cancellation"):
    require(counts[key] > 0, (key, counts))
print("PASS", dict(counts))
