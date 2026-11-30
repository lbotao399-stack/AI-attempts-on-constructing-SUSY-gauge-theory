"""Check the time tilt against all row colorings and uncolored pairings on small tori."""
from functools import cache
from itertools import combinations, combinations_with_replacement


def tilted_cost(period, times, rows):
    """Find an exact extremizing periodic potential on unit time bonds."""
    charge = [0] * period
    selected = set(rows)
    for slot, time in enumerate(times):
        charge[time] += 1 if slot in selected else -1
    flow = []
    current = 0
    for imbalance in charge:
        current += imbalance
        flow.append(current)
    assert current == 0
    median = sorted(flow)[period // 2]
    flow = [value - median for value in flow]
    slopes = [int(value > 0) - int(value < 0) for value in flow]
    balance = sum(slopes)
    for time, value in enumerate(flow):
        if value == 0 and balance:
            slopes[time] = -1 if balance > 0 else 1
            balance += slopes[time]
    assert sum(slopes) == 0
    potential = [0]
    for slope in slopes:
        potential.append(potential[-1] - slope)
    assert potential[-1] == potential[0]
    cost = sum(abs(value) for value in flow)
    assert sum(value * weight for value, weight in zip(charge, potential[:-1])) == cost
    return cost


@cache
def matching(period, times, partners=None):
    """Minimum sum of circular pair distances, optionally for opposite color pairs."""
    if not times:
        return 0
    if partners is None:
        return min(min(gap, period-gap) + matching(period, times[1:j]+times[j+1:])
                   for j in range(1, len(times)) for gap in [abs(times[0]-times[j])])
    return min(min(gap, period-gap) + matching(period, times[1:], partners[:j]+partners[j+1:])
               for j in range(len(partners)) for gap in [abs(times[0]-partners[j])])


def check():
    records = colorings = 0
    for period in range(3, 10):
        for count in (2, 4, 6):
            for times in combinations_with_replacement(range(period), count):
                if times[0] != 0:
                    continue
                gaps = [right-left for left, right in zip(times, times[1:]+(period,))]
                cost = min(sum(gaps[::2]), sum(gaps[1::2]))
                assert cost == matching(period, times)
                assert cost == tilted_cost(period, times, range(0, count, 2))
                for rows in combinations(range(count), count//2):
                    left = tuple(times[j] for j in rows)
                    right = tuple(t for j, t in enumerate(times) if j not in rows)
                    optimum = tilted_cost(period, times, rows)
                    assert optimum == matching(period, left, right) and optimum >= cost
                    colorings += 1
                records += 1
    print(f"{records} cyclic multisets and {colorings} balanced borders passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    check()
