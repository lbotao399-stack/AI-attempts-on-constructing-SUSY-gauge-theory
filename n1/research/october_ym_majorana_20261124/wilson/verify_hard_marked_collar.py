"""Exact finite controls on allocation of rough cells and the Gaussian reserve."""

from itertools import product


def ball(site, radius, period):
    return {(site + shift) % period for shift in range(-radius, radius + 1)}


def components(bad, period):
    remaining = set(bad)
    result = []
    while remaining:
        component = {remaining.pop()}
        stack = list(component)
        while stack:
            neighbors = remaining.intersection(ball(stack.pop(), 4, period))
            remaining.difference_update(neighbors)
            component.update(neighbors)
            stack.extend(neighbors)
        result.append(component)
    return result


def check():
    # Finite-range averaging row (1/4,1/2,1/4) has both Schur sums one.
    # One link per cell here. The test proxy is the linear upper chord |Tφ|/2.
    period = 11
    period_sites = range(period)
    row_supports = [ball(x, 1, period) for x in period_sites]
    count = 0
    multiple = 0
    for magnitudes in product((0, 4), repeat=period):
        for alternating in (False, True):
            phi = tuple((-a if alternating and x % 2 else a)
                        for x, a in enumerate(magnitudes))
            bad = {x for x in period_sites if abs(phi[x]) > 1}
            # 4Tφ is integral. Choose R_x = 3/4 at even and 1 at odd x.
            responses = tuple(phi[(x-1) % period] + 2*phi[x] + phi[(x+1) % period]
                              for x in period_sites)
            thresholds = tuple(6 if x % 2 == 0 else 8 for x in period_sites)
            active = {x for x in period_sites if abs(responses[x]) >= thresholds[x]}
            charged = set()
            charged_collars = 0
            for component in components(bad, period):
                collar = set().union(*(ball(y, 2, period) for y in component))
                assigned = {x for x in active if component.intersection(row_supports[x])}
                assert charged.isdisjoint(assigned)
                charged.update(assigned)
                charged_collars += bool(assigned)
                assert all(row_supports[x] <= collar for x in assigned)
                # 64 R_x² = thresholds[x]². Schur and the chord cost
                # give 64 ΣR_x² ≤ 16 Σ_y∈collar |φ_y|².
                assert sum(thresholds[x]**2 for x in assigned) <= (
                    16 * sum(phi[y]**2 for y in collar))
            assert charged == active
            multiple += charged_collars > 1
            count += 1
    assert multiple > 0
    print(f"PASS: {count} real configurations, {multiple} with charges in "
          "distinct hard collars; all heterogeneous threshold and support bounds.")


if __name__ == "__main__":
    check()
