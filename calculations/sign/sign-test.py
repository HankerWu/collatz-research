"""Day 27 of the true shortcut map. All comparisons use integers or rationals."""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run without -O")

T, K, D = 27, 22, 10**12
N = 1 << K


def jumps(length):
    # For y = r + 2^length*q the first 'length' parities depend only on r,
    # so the endpoint is exactly endpoint(r) + 3^p(r)*q, also for r = 0.
    table = []
    for r in range(1 << length):
        y, p = r, 0
        for _ in range(length):
            if y & 1:
                p += 1
                y = (3*y+1) >> 1
            else:
                y >>= 1
        table.append((y, 3**p, p))
    return table


def sample():
    half, tail = jumps(11), jumps(5)
    pow3 = [3**i for i in range(T+1)]
    scaled = [D*a for a in pow3]
    # The last five steps add at most 31/3 times q_22. The lifted quotient
    # cancels, so all possible continuations are covered by these 32 tests.
    for r, (end, factor, _) in enumerate(tail):
        assert 0 <= 3*(32*end - factor*r) <= 31*factor

    signed = negative_count = sum_q = sum_price = 0
    for x in range(1, N+1):
        y, f, p = half[x & 2047]
        y += f*(x >> 11)
        z, g, j = half[y & 2047]
        z += g*(y >> 11)
        p += j
        # Scale both sums by 3^22. q_22 and cost_22 repeat modulo N.
        weight = N * pow3[K-p]
        sum_q += weight
        sum_price += weight*z
        end, a, h = tail[z & 31]
        end += a*(z >> 5)
        b = 2 if x % 3 == 2 else -1
        negative_count += b < 0
        signed += b * (scaled[p+h] // (end << T))

    avg_q = Q(sum_q, N*pow3[K])
    avg_cost = Q(sum_price, N*pow3[K]) - Q(N+1, 2)
    assert avg_q == Q(4, 3)**K and avg_cost == (avg_q-1)/2
    assert signed == 7702744575
    assert negative_count == N-(N+1)//3
    print(f"PASS t={T} N={N} D={D} signed_floor_sum={signed}")
    print(f"PASS mean_q22={avg_q} mean_cost22={avg_cost} suffix_classes=32")

    # The normalized sum uses b_x/2. Only negative b_x can incur a loss.
    lower = Q(signed-negative_count, 2*D)
    C = avg_cost + Q(31, 3)*avg_q
    # Beyond N, replace 1/V by 1/x. In (jN,(j+1)N] the absolute replacement
    # error, even on a partial block, is <= C/(j^2*N). Sum 1/j^2 <= 2.
    # For the signed 1/x tail, partial sums of b_x/2 have modulus <= 1.
    budget = (1+2*C)/N
    bound = lower-budget
    assert bound > Q(9, 10000)
    print(f"PASS negative_count={negative_count} prefix_lower={lower}")
    print(f"PASS C={C} absolute_signed_tail_bound={budget}")
    print(f"PASS all X>=N (including 2^27 and the natural limit): "
          f"sum b_x/(2*V_27(x)) >= {bound} > 9/10000")


def descent():
    # Separate induction, without jump tables. 1 has already reached 1.
    # Each subsequent source descends into an already verified initial segment.
    longest = witness = 0
    for x in range(2, N+1):
        y, steps = x, 0
        while y >= x:
            y = (3*y+1)//2 if y % 2 else y//2
            steps += 1
            if steps >= 4096 and y >= x:
                raise AssertionError(("unresolved", x, y))
        assert 1 <= y < x
        if steps > longest:
            longest, witness = steps, x
    print(f"PASS all sources 1..{N} reach 1; maximum first strict drop "
          f"for x>=2 is {longest} shortcut steps, first witness x={witness}")


if __name__ == "__main__":
    sample()
    descent()
