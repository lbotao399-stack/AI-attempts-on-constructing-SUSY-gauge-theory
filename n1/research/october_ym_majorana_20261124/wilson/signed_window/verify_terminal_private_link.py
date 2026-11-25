"""Check reduced ordered Wilson block paths and a private crossing bond on tori."""

from collections import Counter
from itertools import product


def move(site, direction, length, period):
    endpoint = list(site)
    endpoint[direction] = (endpoint[direction] + length) % period
    return tuple(endpoint)


def positive_segment(site, direction, length, period):
    return [(move(site, direction, step, period), direction, 1) for step in range(length)]


def forest(root, offset, period):
    word = []
    for direction, length in enumerate(offset):
        word.extend(positive_segment(root, direction, length, period))
        root = move(root, direction, length, period)
    return word, root


def inverse(word):
    return [(site, direction, -orientation) for site, direction, orientation in reversed(word)]


def reduced(word):
    result = []
    for site, direction, orientation in word:
        if result and result[-1] == (site, direction, -orientation):
            result.pop()
        else:
            result.append((site, direction, orientation))
    return tuple(result)


def check(side):
    period = 3 * side
    origin = (0, 0, 0, 0)
    private = {((0, 0, 0, 2), 3), ((1, 0, 0, 2), 3)}
    offsets = list(product(range(3), repeat=4))
    selected = Counter()
    for coarse in product(range(side), repeat=4):
        root = tuple(3 * coordinate for coordinate in coarse)
        for direction in range(4):
            other_root = move(root, direction, 3, period)
            for offset in offsets:
                start, endpoint = forest(root, offset, period)
                finish, _ = forest(other_root, offset, period)
                straight = positive_segment(endpoint, direction, 3, period)
                assert all(link[:2] not in private for link in start + finish)
                word = reduced(start + straight + inverse(finish))
                if coarse == origin and direction == 3:
                    selected[word] += 1
                else:
                    assert all(link[:2] not in private for link in word)
    assert len(selected) == 27 and set(selected.values()) == {3}
    occurrences = Counter()
    for word in selected:
        private_steps = [link for link in word if link[:2] in private]
        assert len(private_steps) <= 1
        for site, direction, orientation in private_steps:
            assert orientation == 1
            occurrences[site, direction] += 1
    assert occurrences == Counter({bond: 1 for bond in private})


if __name__ == "__main__":
    for terminal_side in (2, 3):
        check(terminal_side)
    print("Verified 27 reduced transports, two independent private crossings, and all spectator kernels on sides 2 and 3.")
