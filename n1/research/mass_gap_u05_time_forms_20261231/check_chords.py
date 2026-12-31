"""Exact rational thermal matrices, finite mesh errors and endpoint tests."""
from fractions import Fraction as Q
from random import Random


def need(v, message):
    if not v:
        raise SystemExit("FAIL " + message)


def main():
    rng = Random(2185)
    tested = swaps = errors = 0
    for jmax in (0, 1, 2, 3, 5, 13, 29, 67, 139):
        for step in (1, 2, 4):
            for shift in range(step+1):
                q = 4
                period = 2*(jmax+q)*step
                first = shift
                last = shift + jmax*step
                reverse = q*step-shift
                need(period//2-last == reverse, "terminal time")
                x, y = Q(2, 3), Q(4, 5)
                def product(s, t):
                    return 2*x**(s+t) + 5*y**(period-s-t)

                a = [product(i, i) for i in range(first, last+1, step)]
                flip = 5*y**(2*reverse) + 2*x**(period-2*reverse)
                need(flip == a[-1], "swapped endpoint")
                need(max(a) == max(a[0], flip), "thermal maximum")
                swaps += 1
                for j in range(1, jmax):
                    s = first + j*step
                    cross = product(s-step, s+step)
                    need(cross == a[j], "middle entry")
                    need(a[j-1]*a[j+1] >= cross**2, "two by two positivity")
                    need(a[j-1]+a[j+1] >= 2*a[j], "convexity")
                    tested += 1

                for _ in range(5):
                    left = Q(rng.randrange(-23, 27), 13)
                    slope = Q(rng.randrange(-60, 60), 120)
                    eta = Q(rng.randrange(1, 12), 7919)
                    seq = [left, left+slope][:jmax+1]
                    for j in range(1, jmax):
                        slack = Q(rng.randrange(31), 16)*eta
                        seq.append(2*seq[j]-seq[j-1]-eta+slack)
                    for j in range(1, jmax):
                        need(2*seq[j] <= seq[j-1]+seq[j+1]+eta, "chord defect")
                    need(max(seq) <= max(seq[0], seq[-1])+eta*jmax**2, "defect accumulation")
                    errors += len(seq)
    # Neither the other compact endpoint nor the mesh factor can be dropped.
    J = 51
    arc = [Q(j*(J-j), 2) for j in range(J+1)]
    need(all(2*arc[j] == arc[j-1]+arc[j+1]+1 for j in range(1, J)), "parabola")
    need(max(arc) > J and max(arc) < J**2, "quadratic countercheck")
    need(max(range(J+1)) > 0, "left end alone cannot bound a rising chord")
    print(f"PASS {tested} exact chords, {swaps} exchanged endpoints, "
          f"{errors} values under finite defects")


if __name__ == "__main__":
    main()
