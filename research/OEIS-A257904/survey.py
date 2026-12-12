"""Finite obstruction test for A257904, per target. Lozio."""

from walk import walk


def profile(t, limit=5000, dense=False):
    """Return exact maximum first-hit index plus a witness, or fail explicitly."""
    if not t:
        raise ValueError("The target must be nonzero")
    best = (-1, 0, 0)
    count = 0

    def trace(a, d):
        nonlocal best, count
        count += 1
        exceptional_a = {0, 1}
        exceptional_d = {0}
        for i, (x, y) in enumerate(walk(a, d, limit)):
            exceptional_a.add(x)
            if y < 0:
                exceptional_a.add(1 - y)
            else:
                exceptional_d.add(y)
            if y == t:
                best = max(best, (i, a, d))
                return i, exceptional_a, exceptional_d
        raise RuntimeError((t, a, d, limit))

    i, base_a, base_d = trace(1, 0)
    witness_d = max(base_d) + 1
    # Values outside both finite masks follow (1, 0) after one move.
    # An inert first downward step cannot hit t when -t+1 is excluded.
    witness_a = max(max(base_a), 1 - t) + 1
    best = max(best, (i + 1, witness_a, witness_d))

    def test_explicit(a, d):
        nonlocal best, count
        count += 1
        for index, (_, y) in enumerate(walk(a, d, limit)):
            if y == t:
                best = max(best, (index, a, d))
                return
        raise RuntimeError((t, a, d, limit))

    for d in base_d:
        k, mask, _ = trace(1, d)
        # Excluded starting vertices copy the reference after step 1,
        # unless d already hits t at index zero.
        best = max(best, (k + int(k != 0), max(max(mask), 1 - t) + 1, d))
        for a in mask:
            test_explicit(a, d)
    for a in base_a:
        _, _, mask = trace(a, 0)
        for d in mask - base_d:
            test_explicit(a, d)

    if dense:
        width = 2 * best[0] + 2
        for a in range(width):
            for d in range(width):
                test_explicit(a, d)
                if width != 2 * best[0] + 2:
                    raise AssertionError("A dense test broke the bound")
    return best, count


if __name__ == "__main__":
    for m in range(1, 33):
        for target in [m, -m]:
            (n, a, d), count = profile(target)
            print(target, n, a, d, count, flush=True)
