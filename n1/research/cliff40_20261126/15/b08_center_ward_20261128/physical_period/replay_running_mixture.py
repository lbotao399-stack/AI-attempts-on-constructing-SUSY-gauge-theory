"""Two running endpoint brackets on the complete hot and cold period-45 orbits."""
from fractions import Fraction as F

from replay_orbits import coefficients
from replay_running_origin_bias import HERE, bernstein, bounds_in_units, enlarge
from replay_running_rows import read


def odds(probability):
    return probability / (1 - probability)


def check():
    fields = read([HERE / "ward_running_pilot.xz", HERE / "ward_running_orbit.xz"])
    root_cells = ((845933, 845988), (810911, 810946))
    expected = (((-4749, -4732), (-380744, -380714)),
                ((1316, 1319), (-65168, -65163)))
    for sign, root, margins in zip((-1, 1), root_cells, expected, strict=True):
        means = []
        for hot in (0, 1):
            origins = fields[45, hot, sign]
            assert set(origins) == set(range(45))
            means.append(enlarge([[sum(v[c][j] for v in origins.values()) / 45
                                   for j in range(4)] for c in range(3)]))
        numerator = coefficients(*means, 2)
        determinant = coefficients(*means, 0)
        assert numerator[0][1] < 0 < numerator[2][0]
        assert all(hi < 0 for _, hi in determinant)
        lo, hi = (F(i, 10**6) for i in root)
        assert bernstein(numerator, lo)[1] < 0 < bernstein(numerator, hi)[0]
        values = tuple(bounds_in_units(bernstein(q, F(83, 100))) for q in (numerator, determinant))
        assert values == margins
        print("mass sign", sign, "root in millionths", root, "P and D at 83/100 in 1e-18", values)
    minus, plus = [[odds(F(i, 10**6)) for i in bounds] for bounds in root_cells]
    drift = plus[0]/minus[1], plus[1]/minus[0]
    assert F(780723, 10**6) < drift[0] <= drift[1] < F(781232, 10**6)
    print("critical hot/cold odds ratio in millionths: (780723, 781232)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable all certificate assertions")
    check()
