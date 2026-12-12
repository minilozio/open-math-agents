"""Finite checks for the (a, d) walk in OEIS A257904. Lozio."""


def walk(a, d, n):
    """Yield the initial pair followed by n steps on nonnegative vertices."""
    if a < 0 or n < 0:
        raise ValueError("The initial value and step count must be nonnegative")
    # Vertex j is bit j. Difference delta is bit offset + delta.
    # After k >= 1 moves the new vertex is at most 2*k + 1.
    offset = max(a, 2 * n + 1)
    visited = 1 << a
    differences = (1 << (offset + d)) if abs(d) <= offset else 0
    yield a, d
    for _ in range(n):
        free = ~(visited | (differences >> (offset - a)) | 1)
        b = (free & -free).bit_length() - 1
        d = b - a
        a = b
        visited |= 1 << a
        differences |= 1 << (offset + d)
        yield a, d


def check(a, d, count):
    """Cross-check against the unoptimized greedy definition and the bounds."""
    vertices = {a}
    differences = {d}
    x = a
    pos = neg = 0
    for k, (y, delta) in enumerate(walk(a, d, count)):
        if not k:
            continue
        z = 1
        while z in vertices or z - x in differences:
            z += 1
        assert y == z and delta == y - x
        vertices.add(y)
        differences.add(delta)
        x = y
        pos += delta > 0
        neg += delta < 0
        assert 2 * k < 11 * pos + 2 + 2 * a
        assert 2 * k < 11 * neg + 48
        if d >= 0 and k > a and (k - a) % 11 == 0:
            assert (k - a) // 11 in vertices
        if (2 * k - 2 * a - 38) % 11 in {0, 10}:
            m = (2 * k - 2 * a - 37) // 11
            if m >= 1:
                b = 11 * m + 2 * a + 39
                assert len({v for v in differences - {d} if 1 <= v <= b}) >= m
                assert len({v for v in differences - {d} if 1 <= -v <= b}) >= m


if __name__ == "__main__":
    for start in [0, 1, 2, 9, 21, 1000]:
        for first in [-2000, -17, -1, 0, 1, 2, 11, 1200]:
            check(start, first, 400)
    print("48 starting pairs, 400 steps each, all checks passed")
