"""Finite shortcut cycles. Word arithmetic and all comparisons are exact."""
from fractions import Fraction as Q
from hashlib import sha256

if not __debug__:
    raise SystemExit("Run without -O")

SCALE = 10**12


def real_ranks(n, k):
    """All positive-integer arrivals through the third multiplier, including day 0."""
    y = n
    for j in range(1, k+1):
        assert y % 2
        y = (3*y+1)//2
        first = Q(2, 3)**j
        limit = first * Q(3, 2)
        expected = [(first, n, j), (first*Q(4, 3), (4*n-1)//3, j+2),
                    (limit, (3*n+1)//2, j-1)]
        hits = []
        # Every arrival from x has q*y >= x. All candidates here reach 1,
        # and neither 1 nor 2 can visit the target afterwards.
        assert y > 2
        for x in range(1, int(limit*y)+1):
            z, q = x, Q(1)
            for r in range(256):
                if z == 1:
                    break
                if z == y and q <= limit:
                    hits.append((q, x, r))
                if z % 2:
                    q *= Q(2, 3)
                    z = (3*z+1)//2
                else:
                    q *= 2
                    z //= 2
            else:
                raise AssertionError(("unresolved", x))
        assert sorted(hits) == expected
        print(f"PASS integer n={n} j={j} target={y} ranks(q,x,t)",
              " ".join(f"({q},{x},{r})" for q, x, r in expected))
    assert y % 2 == 0


def affine(word):
    """Return (3^p,A) for 2^P U^P(x) = 3^p x + A, by concatenation."""
    if len(word) <= 96:
        a, h = 0, 1
        for j, symbol in enumerate(word):
            if symbol == ord("O"):
                a, h = 3*a + (1 << j), 3*h
        return h, a
    cut = len(word)//2
    h, a = affine(word[:cut])
    g, b = affine(word[cut:])
    return h*g, g*a + (b << cut)


def clock(w):
    # Prove every floor(j*log_2(3)) by an integer bracket, no floating point.
    assert (1 << 176251) < 3**111202 and 3**190537 < (1 << 301994)
    out = bytearray()
    last = 0
    for j in range(1, w+1):
        end = j*176251//111202
        assert end == (j*301994-1)//190537 and end-last in (1, 2)
        out.append(end-last)
        last = end
    assert last == (3**w).bit_length()-1
    return out


def tail(n, gaps):
    # Check the integral backward word and B = sum 3^(j-1)/2^A_j.
    z, b, length = n, 0, 0
    for i, a in enumerate(gaps):
        assert 4 <= a <= 7 and (i or a == 4)
        assert (z << a) % 9 in (4, 7)
        z = ((z << a)-1)//3
        b = (b << a) + 3**i
        length += a
    assert (n << length) - b == 3**len(gaps)*z
    return b, length


def endpoints(A, den, n, k, gaps):
    # Keep the common odd denominator den, even if the fraction reduces.
    assert den % 2 and den % 3 and (A-n*den) % (2**k * 3**len(gaps)) == 0
    z, x = A, n
    for _ in range(k):
        assert z % 2 == x % 2 == 1
        z, x = (3*z+den)//2, (3*x+1)//2
    assert z % 2 == 1 and x % 2 == 0
    z, x, worst = A, n, A-n*den
    for a in gaps:
        for _ in range(a-1):
            z, x = 2*z, 2*x
            worst = max(worst, z-x*den)
        assert (2*z-den) % 3 == (2*x-1) % 3 == 0
        z, x = (2*z-den)//3, (2*x-1)//3
        assert z % 2 and x % 2 and z % 3 and x % 3
        worst = max(worst, z-x*den)
    assert worst * 3**(len(gaps)-1) == ((A-n*den) << (sum(gaps)-1))
    return worst


def run(n, k, d, gaps, p, ell):
    D = len(gaps)
    assert 3**(D-1) < n*n <= 3**D
    assert n % 3**d == 1 and n % 2**(k+1) == 2**k-1 and 2**k*3**d >= n
    assert D >= d >= 1 and ell > k >= 1 and p % 2
    w = p-ell-D
    assert w > 0 and w % 2
    sizes = clock(w)
    b, length = tail(n, gaps)
    H = 3**p
    P = H.bit_length()
    den = (1 << P) - H
    e = P-ell-sum(sizes)-length
    assert e > 0 and 0 < den < H
    # B=b/2^length. Q-1 < (1+B)/(n-B) by exact cross multiplication.
    assert ((n << length)-b) << (P-length) < (n+1)*H
    # A/den=m and A/H=R. Bound A for EVERY choice of OE or EO.
    # At completed middle blocks q/q_front is in (1/2,1]; within each
    # block it is in (1/3,2]. Each odd cost is at most 2*q_front/3.
    base = H - (3**(p-ell) << ell) + (b << (P-length))
    upper = base + ((2*w*3**(p-ell-1)) << ell)
    assert n*den < base <= upper < (n+1)*den
    assert 20*base > 21*H and 10*upper < 11*H
    # Prefix multipliers are <1 except at the cut and full return. The
    # final runs checked backwards start at Q<2 and use E^(a-1)O, a>=4.
    # Each interior q is > q_front/3, also in the bridge and end runs.
    assert 2*(1 << ell) < 3**ell
    peak_factor = (3*(10*n+21)*3**ell)//(10*(1 << ell)*p*p)+1
    max_delta = (upper-n*den) << (length-1)
    tail_den = den*3**(D-1)
    print(f"n={n} k={k} d={d} D={D} gaps={gaps} p={p} P={P} "
          f"ell={ell} w={w} e={e} choices=2^{sizes.count(2)}")
    print(f"  uniform peak < {peak_factor}*p^2, "
          f"all-tail error < 1: {max_delta < tail_den}")
    if n == 7 and p > 10000:
        assert max_delta < tail_den
    suffix = b"E"*e + b"".join(b"O"+b"E"*(a-1) for a in reversed(gaps))
    previous = None
    for order in (b"OE", b"EO"):
        mid = b"".join(b"O" if a == 1 else order for a in sizes)
        word = b"O"*ell + mid + suffix
        assert len(word) == P and word.count(b"O") == p
        h, A = affine(word)
        g, mid_A = affine(mid)
        assert h == H and g == 3**w
        assert A == base + ((mid_A*3**D) << ell) and base < A <= upper
        # Closure makes each prefix legal: reduce the full numerator
        # modulo 2^j and cancel the suffix's odd multiplier. The j-step
        # numerator is divisible by 2^j, forcing the prescribed parities.
        assert H*A + den*A == (A << P)
        worst = endpoints(A, den, n, k, gaps)
        if previous is not None:
            assert A > previous
        previous = A
        if P <= 2000:
            z = A
            for j, bit in enumerate(word):
                assert (z & 1) == (bit == ord("O"))
                assert z < peak_factor*p*p*den and (z > A if j else z == A)
                z = (3*z+den)//2 if z % 2 else z//2
            assert z == A
        print(f"  PASS {order.decode()} floor(10^12 * (m-n,R,max_tail_error)) = "
              f"{(A-n*den)*SCALE//den} {A*SCALE//H} {worst*SCALE//den}")
        print("  word SHA256", sha256(word).hexdigest())


if __name__ == "__main__":
    real_ranks(7, 3)
    real_ranks(19, 2)
    run(19, 2, 2, (4, 7, 4, 6, 6, 4), 617, 40)
    # 7 mod 9 also admits a first gap of 4: 16*7 = 4 mod 9.
    run(7, 3, 1, (4, 4, 7, 5), 333, 32)
    run(7, 3, 1, (4, 4, 7, 5), 279821, 60)
