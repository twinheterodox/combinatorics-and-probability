"""Exact finite illustrations for How much space does it take to hide the arrow of time?"""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from math import comb


def require(condition):
    if not condition:
        raise AssertionError("finite check failed")


def parity(x):
    return x.bit_count() & 1


def group(y, x):
    # Position j - 1 is indexed by the nonzero binary triple j.
    return sum((y ^ parity(x & j)) << (j - 1) for j in range(1, 8))


def percentage(ratio):
    with localcontext() as ctx:
        ctx.prec = 40
        return format(Decimal(100 * ratio.numerator) / ratio.denominator, ".10f")


def example():
    codes = []
    for b in range(2):
        words = {group(s ^ b, x) | (group(s, xp) << 7)
                 for s, x, xp in product(range(2), range(8), range(8))}
        require(len(words) == 128)
        codes.append(words)
    require(codes[0].isdisjoint(codes[1]))
    require({w ^ 127 for w in codes[0]} == codes[1])

    # A witness must vanish on the span for label zero and pair to 1 with the shift.
    sizes = Counter()
    for mask in range(1 << 14):
        if parity(mask & 127) and not any(parity(mask & w) for w in codes[0]):
            sizes[mask.bit_count()] += 1
    require(min(sizes) == 6 and sizes[6] == 49)
    chosen = 7 | (7 << 7)  # indices 1,2,3 in both groups
    for b in range(2):
        require(all(parity(chosen & w) == b for w in codes[b]))
    six = Fraction(sum(comb(6, j) * 99 ** (6 - j) for j in (0, 2, 4, 6)), 100**6)
    require(six == (1 + Fraction(98, 100)**6) / 2)
    print("14-bit layer: 16384 subsets, minimum witness size 6, 49 of that size")
    print("Six-site parity success (%):", percentage(six))

    # Integer numerators of the two likelihoods, with one common denominator.
    den = 128 * 100**14
    masses = [99 ** (14 - j) for j in range(15)]
    classes = Counter(tuple(sum(masses[(obs ^ c).bit_count()] for c in code)
                            for code in codes) for obs in range(1 << 14))
    for b in range(2):
        require(sum(n * pair[b] for pair, n in classes.items()) == den)
    numerator = sum(n * m * max(f1 * g0, f0 * g1)
                    for (f0, f1), n in classes.items()
                    for (g0, g1), m in classes.items())
    success = Fraction(numerator, 2 * den**2)
    require(percentage(success) == "99.9478649721")
    print("Likelihood pairs:", len(classes))
    print("Two full frames, optimal success (%):", percentage(success))
    print("Two full frames, optimal error:", 1 - success)


def paths():
    # Each two-bit group encodes (u, u+b). Use noisy stationary transitions.
    swap = lambda x: ((x & 3) << 2) | (x >> 2)
    clean = [a | (b << 2) for a in (1, 2) for b in (0, 3)]
    mass = [sum(99 ** (4 - (z ^ c).bit_count()) for c in clean) for z in range(16)]
    transition = [[mass[y ^ swap(x)] for y in range(16)] for x in range(16)]
    den = 4 * 100**4
    require(all(sum(row) == den for row in transition))
    require(all(sum(col) == den for col in zip(*transition)))
    require(transition[0][1] != transition[1][0])
    # The fixed schedules cover all branches of any deterministic strategy.
    count = 0
    for i, j, k in product(range(4), repeat=3):
        forward = [0] * 8
        backward = [0] * 8
        for x, y, z in product(range(16), repeat=3):
            t = 4 * ((x >> i) & 1) + 2 * ((y >> j) & 1) + ((z >> k) & 1)
            forward[t] += transition[x][y] * transition[y][z]
            backward[t] += transition[z][y] * transition[y][x]
        require(sum(forward) == 16 * den**2 and forward == backward)
        count += 8
    print("Four lights, three frames: asymmetric full law,", count,
          "matching schedule/answer probabilities")


def components(mask, neighbors):
    while mask:
        active = mask & -mask
        reached = 0
        while active:
            bit = active & -active
            active ^= bit
            reached |= bit
            active |= neighbors[bit.bit_length() - 1] & mask & ~reached
        yield reached
        mask ^= reached


def unequal_widths():
    # Abstract observations x+b, x+y, y with widths 3, 2, 1.
    incident = [(0,), (0, 1), (1,)]
    widths = [3, 2, 1]
    heights = [3, 2]
    labels = [('Y', e, j) for e, t in enumerate(widths) for j in range(1, t + 1)]
    labels += [('V', v, j) for v, t in enumerate(heights) for j in range(1, t)]
    bits = {label: 1 << i for i, label in enumerate(labels)}
    y = lambda e, j: bits.get(('Y', e, j), 0)
    comp = lambda v, j: bits['V', v, j]
    checks = []
    for e, t in enumerate(widths):
        for j in range(1, t):
            checks.append(y(e, j) | y(e, j + 1) |
                          sum(comp(v, j) for v in incident[e]))
    neighbors = [0] * len(labels)
    for row in checks:
        for i in range(len(labels)):
            if row & (1 << i):
                neighbors[i] |= row ^ (1 << i)

    # Encode every assignment to confirm the checks contain the true words.
    words = set()
    for b, x1, x2, x3, y1, y2 in product(range(2), repeat=6):
        vector = (b ^ x1, b ^ x2, b ^ x3, x1 ^ y1, x2 ^ y2, y1,
                  x1 ^ x2, x2 ^ x3, y1 ^ y2)
        word = sum(value << i for i, value in enumerate(vector))
        require(all(parity(word & c) == 0 for c in checks))
        words.add(word)
    limit = 1 << len(labels)
    allowed = [w for w in range(limit) if not any(parity(w & c) for c in checks)]
    require(words == set(allowed))
    # For any clean word the possible nearest residuals depend only on the errors.
    # Test every minimizer, including ties.
    tally = changed = 0
    for noise in range(limit):
        distance = min((noise ^ w).bit_count() for w in allowed)
        for residual in allowed:
            if (noise ^ residual).bit_count() != distance:
                continue
            tally += 1
            shifts = [0, 0]
            accountable = set()
            for part in components(residual, neighbors):
                length = part.bit_count()
                require(2 * (part & noise).bit_count() >= length)
                require(all(not parity(part & c) for c in checks))
                level = next(i for i in range(1, length + 2)
                             if all(not (part & y(e, i)) for e in range(3)))
                z = [parity(part & sum(comp(v, j) for j in range(1, level)))
                     if t >= level else 0 for v, t in enumerate(heights)]
                shifts = [a ^ b for a, b in zip(shifts, z)]
                for e, t in enumerate(widths):
                    effect = parity(part & y(e, 1)) ^ (sum(z[v] for v in incident[e]) % 2)
                    anchors = sum(1 << i for i, (kind, idx, j) in enumerate(labels)
                                  if (idx == e if kind == 'Y' else idx in incident[e]))
                    if effect:
                        require(length >= t and bool(part & anchors))
                        accountable.add(e)
            changed += int(any(shifts))
            for e in range(3):
                left = parity(residual & y(e, 1)) ^ (sum(shifts[v] for v in incident[e]) % 2)
                require(not left or e in accountable)
    require(changed > 0)
    print("Unequal widths: 512 flip patterns,", tally, "nearest residuals,",
          changed, "nonzero reassignments")


def schedules():
    total = 0
    previous = 1
    for H in range(1, 13):
        current = 1
        for h in range(1, H + 1):
            current *= (6 + min(h, H - h))**2
        require(current == previous * (6 + H // 2)**2)
        previous = current
        for choices in product((1, 2), repeat=H):
            s = t = 1
            K = 16
            for h, multiplier in enumerate(choices, start=1):
                d = min(h, H - h)
                B = multiplier * (6 + d)**2
                s *= B
                new_t = (s + (1 << d) - 1) >> d
                new_K = 4 * (2 * (7 + d) - 1).bit_length()
                require(t <= new_t <= 2 * B * t and 18**h <= new_t)
                require((1 << K) >= B**2 and new_K <= 2 * K)
                require(new_t * (1 << d) <= 2 * s)
                t, K = new_t, new_K
            require(t == s == current * 2**choices.count(2))
            total += 1
    print("Schedules at heights 1 through 12:", total)


def tile():
    # One 33-position tile. The first 16 integers are the columns of G.
    # The last is h. Bit i (starting at the least significant) gives row i.
    columns = (
        0x0512B1C52, 0x019FF747B, 0x188040149, 0x0860BCF57, 0x1031BA33A,
        0x0D63BAD43, 0x1D417BF7C, 0x1763D2B00, 0x09EDE5F8B, 0x1DCC2F8D3,
        0x03C210BA6, 0x1B7CB8AF6, 0x17A529632, 0x1D80E3DE0, 0x0C80FD2F2,
        0x0D0856C22, 0x106F84277,
    )
    require(all(0 <= x < 1 << 33 for x in columns))
    words = [0]
    for column in columns:
        words += [word ^ column for word in words]
    require(len(words) == 1 << 17 and min(w.bit_count() for w in words[1:]) == 5)

    # A selector must kill all G columns. To read the bit it must pair to 1 with h.
    rows = [sum(((v >> i) & 1) << j for j, v in enumerate(columns)) for i in range(33)]
    dual = Counter()
    for weight in range(1, 6):
        for subset in combinations(rows, weight):
            value = 0
            for row in subset:
                value ^= row
            if value & 65535 == 0:
                dual[weight, value >> 16] += 1
    require(dual == {(5, 0): 2, (5, 1): 1})
    for sites, label in (((1, 10, 14, 24, 28), 1), ((2, 9, 25, 26, 32), 0)):
        selector = sum(1 << (pos - 1) for pos in sites)
        require(all((selector & col).bit_count() % 2 == 0 for col in columns[:-1]))
        require((selector & columns[-1]).bit_count() % 2 == label)
    print("33-bit tile: 131072 inputs, minimum distance 5, minimum witness size 5")
    require(17**8 < 2 * 16**8 and 101**32 < 2 * 100**32)
    for m in range(17, 257):
        volume = sum(comb(m, j) for j in range(m // 16 + 1))
        d = m // 2
        require(((1 << (d + 1)) + (1 << (m - d))) * volume < 1 << m)
    print("Volume and flip-tail constants verified, union bounds for sizes 17 through 256")

    # Section 11 uses G only. Before h is added the list has length 2**16.
    private_seeds(words[:1 << 16])


def private_seeds(source_words):
    # Every parity of the responses involves at least five source sites.
    d = 16
    require(source_words[0] == 0 and len(source_words) == 1 << d)
    require(min(word.bit_count() for word in source_words[1:]) == 5)
    # The viewer guesses forward when the residual has weight < d/4.
    correct_forward = Fraction(sum(comb(d, j) * 99**(d-j) for j in range(d)
                                   if 4*j < d), 100**d)
    correct_reverse = Fraction(sum(comb(d, j) for j in range(d+1)
                                   if 4*j >= d), 2**d)
    success = (correct_forward + correct_reverse) / 2
    require(percentage(success) == "99.4674046694")
    require(101**4 < 2 * 100**4 and 2 * 3**4 < 4**4)
    print("Private seeds: 33 sources, 16 responses, minimum source support 5")
    print("49 lights, threshold test success (%):", percentage(success))



def packing():
    # Test arithmetic after choosing K and n, using small synthetic A0 and x0.
    # No estimate of the size threshold or the routing constant is assumed.
    thin = wide = scales = 0
    for A, n in product((1, 3, 5), (33, 42, 63)):
        x0 = 3
        K = max(4, 2 * A * x0)
        require(n >= K)
        for L in (K*n, K*n + 1, (K+6)*n-1, (K+11)*n+2):
            for w in range(1, L+1):
                if w <= n:
                    thin += 1
                    q = L // (2*n)
                    require(q >= 1 and 2*q*n <= L and 4*q*w*n >= w*L)
                    continue
                wide += 1
                a = (n*w + L-1) // L
                require(1 <= a <= n and w*n <= a*L and w >= a*A*x0)
                require(2*w >= a*min(w, L // n) and 2*w*n >= a*min(w*n, L))
                # Exercise every possible integer S in [x/2, x].
                low = (w+2*A*a-1) // (2*A*a)
                high = w // (A*a)
                require(1 <= low <= high)
                for S in range(low, high+1):
                    q = L // (A*n*S)
                    M = a*n
                    require(q >= 1 and A*a*S <= w and A*n*q*S <= L)
                    require(4*A*A*M*q*S*S >= w*L and 2*A*M*S >= n*w)
                    scales += 1
    print("Packing: thin rectangles", thin, "wide rectangles", wide,
          "wide rectangle/scale choices", scales)


if __name__ == "__main__":
    example()
    paths()
    unequal_widths()
    schedules()
    tile()
    packing()
