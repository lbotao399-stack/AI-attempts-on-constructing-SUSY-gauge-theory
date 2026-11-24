"""Check reflected compact-block paths by free-group word reduction."""

from itertools import product

PERIOD = 12


def move(site, axis, length):
    pos = list(site)
    pos[axis] += length
    return tuple(pos)


def line(site, axis, length):
    step = 1 if length >= 0 else -1
    return [move(site, axis, step * index) for index in range(abs(length) + 1)]


def root_path(site, offset):
    path = [site]
    for axis, length in enumerate(offset):
        path.extend(line(path[-1], axis, length)[1:])
    return path


def block_path(root, axis, offset):
    left = root_path(root, offset)
    right = root_path(move(root, axis, 3), offset)
    return left + line(left[-1], axis, 3)[1:] + list(reversed(right))[1:]


def attach(*paths):
    result = list(paths[0])
    for path in paths[1:]:
        assert result[-1] == path[0]
        result.extend(path[1:])
    return result


def word(vertices):
    result = []
    for src, dst in zip(vertices, vertices[1:]):
        axis, = [i for i in range(4) if src[i] != dst[i]]
        sign = dst[axis] - src[axis]
        assert abs(sign) == 1
        base = src if sign == 1 else dst
        letter = (tuple(x % PERIOD for x in base), axis, sign)
        if result and result[-1] == (letter[0], axis, -sign):
            result.pop()
        else:
            result.append(letter)
    return result


def check():
    count = 0
    for t, axis, offset in product(range(4), range(4), product(range(3), repeat=4)):
        root = (3*t, 9, 0, 9)
        fine = block_path(root, axis, offset)
        reflected = [(8-site[0], *site[1:]) for site in fine]
        early_source = move(reflected[0], 0, -2)
        early_target = move(reflected[-1], 0, -2)
        combined = attach(line(early_source, 0, 2), reflected, line(reflected[-1], 0, -2))
        target_offset = (2-offset[0], *offset[1:])
        if axis == 0:
            expected = list(reversed(block_path(early_target, axis, target_offset)))
        else:
            expected = block_path(early_source, axis, target_offset)
        assert word(combined) == word(expected), (t, axis, offset)
        count += 1
    for depth in range(1, 9):
        b = 3**depth
        for T, step in product(range(1, 6), (0, 1)):
            if T + step >= 6:
                continue
            low, high = T, T + step
            for _ in range(depth):
                low, high = 3*low, 3*high+2
            assert (low, high) == (b*T, b*(T+step)+b-1)
            assert (b-1)//2 < low <= high < (b-1)//2+6*b
    print(f"{count} exact reflected path words; support recursion through depth 8")


if __name__ == "__main__":
    check()
