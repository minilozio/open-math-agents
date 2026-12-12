"""Finite measurements for the two scalar hypotheses of A257904. Lozio."""

from walk import walk


def stats(a, d, n):
    p = q = s = sneg = 0
    peak = trough = troughs = 0
    last_err = 0
    best_gap = 0
    for i, (x, y) in enumerate(walk(a, d, n)):
        if y > 0:
            p += 1
            s += y
        elif y < 0:
            q += 1
            sneg -= y
        if not i:
            continue
        error = 2 * s - p * (p + 1)
        if i >= n // 2:
            peak = max(peak, error / (2 * i))
        if 32 * error > i:
            last_err = i
        if 16 * (2*x + (q + 1)*(q + 2) - p*(p + 1)) >= i:
            trough = i
            troughs += 1
        best_gap = max(best_gap, ((q + 1) * (q + 2) - 2 * sneg - 1) // 2)
    return (a, d, n, round(peak, 6), last_err, trough, troughs, best_gap)


if __name__ == "__main__":
    print("a,d,steps,max_Ep_over_n_second_half,last_violation,last_trough,trough_count,best_negative_radius")
    for a in [0, 1, 2, 3, 5, 10, 28, 73]:
        for d in [0, 1, 2, 3, 7, 13, 30]:
            print(*stats(a, d, 12000), sep=",", flush=True)
