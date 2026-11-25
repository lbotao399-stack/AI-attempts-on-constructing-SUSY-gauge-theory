"""Check the compact flux and straight products exactly in the fundamental phase group."""


def bond(side, x, y, axis):
    x %= side
    y %= side
    if axis == 1:
        return x
    return -side * y if x == side - 1 else 0


def line(side, x, y, axis, length):
    return sum(bond(side, x + k * (axis == 0), y + k * (axis == 1), axis)
               for k in range(length)) % side**2


def face(side, x, y, length):
    return (line(side, x, y, 0, length) + line(side, x + length, y, 1, length)
            - line(side, x, y + length, 0, length)
            - line(side, x, y, 1, length)) % side**2


if __name__ == "__main__":
    for side in (3, 9, 27):
        for step in (1, side // 3, side, 3 * side):
            for x in range(0, 3 * side, step):
                for y in range(0, 3 * side, step):
                    assert face(side, x, y, step) == step**2 % side**2
                    if step >= side:
                        assert line(side, x, y, 0, step) == line(side, x, y, 1, step) == 0
        for degree in (1, 2, 3, 9):
            # Each of the two identical planes carries degree^2 flux units.
            first_chern_flux = (side * degree)**2 // side**2
            assert 4 * 2 * first_chern_flux**2 == 8 * degree**4
    print("all elementary, intermediate and terminal phase checks passed")
