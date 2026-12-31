#!/usr/bin/env python3
"""Exact-arithmetic certificates for pointwise decoding of quantum random access codes.

Only the Python standard library is used. Every accepted comparison is between
integers or rational numbers (fractions.Fraction); square roots are replaced by
rational bounds whose direction is checked by squaring. Floating-point numbers
occur only in printed summaries.

Conventions: b = 2p - 1, words have entries +1 and -1, t denotes the worst
simultaneous signed bias of a code and (1 - t)/2 its worst bit error. The
conjectured bound 2p(1-p) on the error is equivalent to t >= b^2.

Usage:  python3 verify_certificates.py            run all checks
        python3 verify_certificates.py sos ratio  run selected checks
        python3 verify_certificates.py --list     list the check names
"""
import gzip
import itertools
import json
import sys
import time
from collections import Counter
from fractions import Fraction as F
from math import comb, isqrt
from operator import mul
from pathlib import Path
from random import Random

DATA = Path(__file__).resolve().parent / "data"
UNIT = 10**20


class CertificateError(Exception):
    """An exact comparison or identity required by a certificate failed."""


def require(condition, message):
    if not condition:
        raise CertificateError(message)


# --------------------------------------------------------------------------
# Rational helpers
# --------------------------------------------------------------------------

def root(x, up=True):
    """A multiple of 10^-20 bounding sqrt(x) from above or from below."""
    x = F(x)
    require(x >= 0, "square root of a negative number")
    v = isqrt(x.numerator * UNIT**2 // x.denominator)
    require(F(v * v, UNIT**2) <= x < F((v + 1) ** 2, UNIT**2), "square root rounding")
    return F(v + int(up), UNIT)


def ceiling(x, digits):
    i = -(-x.numerator * 10**digits // x.denominator)
    return f"{i // 10**digits}.{i % 10**digits:0{digits}d}"


def floor_(x, digits):
    i = x.numerator * 10**digits // x.denominator
    return f"{i // 10**digits}.{i % 10**digits:0{digits}d}"


def is_prime(p):
    return p > 1 and all(p % k for k in range(2, isqrt(p) + 1))


# --------------------------------------------------------------------------
# Small rational matrices
# --------------------------------------------------------------------------

def identity(d):
    return [[F(int(i == j)) for j in range(d)] for i in range(d)]


def combination(terms, d):
    out = [[F(0)] * d for _ in range(d)]
    for c, m in terms:
        if c:
            for i in range(d):
                for j in range(d):
                    out[i][j] += c * m[i][j]
    return out


def trace(m):
    return sum(m[i][i] for i in range(len(m)))


def trace_product(a, b):
    return sum(a[i][j] * b[j][i] for i in range(len(a)) for j in range(len(a)))


def positive_semidefinite(m):
    """Exact symmetric elimination. A zero pivot must have a zero row."""
    d = len(m)
    m = [[F(v) for v in row] for row in m]
    require(all(m[i][j] == m[j][i] for i in range(d) for j in range(i)), "matrix is not symmetric")
    for k in range(d):
        pivot = m[k][k]
        if pivot < 0 or (pivot == 0 and any(m[k][j] for j in range(k, d))):
            return False
        if pivot == 0:
            continue
        for i in range(k + 1, d):
            c = m[k][i] / pivot
            if c:
                for j in range(i, d):
                    m[i][j] -= c * m[k][j]
                    m[j][i] = m[i][j]
    return True


def realify(m):
    """Real symmetric form [[Re, -Im], [Im, Re]] of a complex matrix of pairs."""
    return ([[z[0] for z in row] + [-z[1] for z in row] for row in m]
            + [[z[1] for z in row] + [z[0] for z in row] for row in m])


def code_bounds(words, states, tests, weights, dual):
    """Check a finite code and a dual certificate.

    states   positive matrices R_x with positive trace; the encoding is R_x / tr R_x
    tests    Hermitian A_i with -I <= A_i <= I; test i has effects (I +- A_i)/2
    weights  nonnegative numbers w_{x,i}, not all zero
    dual     a matrix Z with Z >= sum_x (sum_i w_{x,i} x_i y_i) R_x for every y

    Put W = sum_{x,i} w_{x,i} tr R_x and let G_y be the sum on the right. For any word
    POVM (Q_y) the average signed bias under the prior w_{x,i} tr R_x / W is
    sum_y tr(Q_y G_y) / W <= tr Z / W, whether or not the measurement is coherent.
    Returns the least separate bias and this upper bound on the simultaneous bias.
    """
    n, d = len(tests), len(dual)
    require(len(words) == len(set(words)) == len(states) == len(weights), "word list")
    require(set(words) == set(itertools.product((1, -1), repeat=n)), "every word must be encoded")
    for a in tests:
        for s in (1, -1):
            require(positive_semidefinite(combination([(1, identity(d)), (s, a)], d)), "test norm")
    separate = []
    for x, r, w in zip(words, states, weights):
        require(positive_semidefinite(r) and trace(r) > 0, "state positivity")
        require(len(w) == n and min(w) >= 0, "prior weights")
        separate += [x[i] * trace_product(r, tests[i]) / trace(r) for i in range(n)]
    mass = sum(sum(w) * trace(r) for w, r in zip(weights, states))
    require(mass > 0, "prior mass")
    for y in itertools.product((1, -1), repeat=n):
        terms = [(-sum(w[i] * x[i] * y[i] for i in range(n)), r)
                 for x, r, w in zip(words, states, weights)]
        require(positive_semidefinite(combination([(1, dual)] + terms, d)), "dual inequality")
    return min(separate), trace(dual) / mass


# --------------------------------------------------------------------------
# 1. Sum-of-squares upper bounds on the fixed-length slopes
# --------------------------------------------------------------------------

def shapes(size, largest=None):
    if size == 0:
        yield ()
        return
    for r in range(min(size, largest or size), 0, -1):
        for rest in shapes(size - r, r):
            yield (r,) + rest


def permutation_sign(p):
    return (-1) ** sum(p[j] > p[i] for i in range(len(p)) for j in range(i))


def block_permutations(n, blocks):
    for images in itertools.product(*(itertools.permutations(b) for b in blocks)):
        p = list(range(n))
        for block, image in zip(blocks, images):
            for i, j in zip(block, image):
                p[i] = j
        yield tuple(p)


def young_symmetrizer(n, first, shape):
    """Row symmetrizer times column antisymmetrizer on the letters first..n-1."""
    rows, k = [], first
    for r in shape:
        rows.append(tuple(range(k, k + r)))
        k += r
    require(k == n, "shape has the wrong size")
    columns = [tuple(r[i] for r in rows if i < len(r)) for i in range(shape[0])]
    out = Counter()
    for g in block_permutations(n, rows):
        for h in block_permutations(n, columns):
            out[tuple(g[h[i]] for i in range(n))] += permutation_sign(h)
    return {p: c for p, c in out.items() if c}


def adjoint_square(n, y):
    """Coefficients of y* y in the group algebra."""
    out = Counter()
    for g, a in y.items():
        inverse = [0] * n
        for i, j in enumerate(g):
            inverse[j] = i
        for h, b in y.items():
            out[tuple(inverse[j] for j in h)] += a * b
    return {p: c for p, c in out.items() if c}


def reduced_product(u, v):
    """The reduced word of u* v in the free product of copies of Z/2."""
    i = 0
    for a, b in zip(u, v):
        if a != b:
            break
        i += 1
    return u[i:][::-1] + v[i:]


def letter_parity(word):
    p = 0
    for i in word:
        p ^= 1 << i
    return p


class Orbits:
    """Canonical words modulo reversal and relabelling (optionally fixing letter 0)."""

    def __init__(self, fixed):
        self.fixed, self.memo = fixed, {}

    def __call__(self, word):
        key = self.memo.get(word)
        if key is None:
            forms = []
            for v in (word, word[::-1]):
                names = {0: 0} if self.fixed else {}
                forms.append(tuple([names.setdefault(i, len(names)) for i in v]))
            key = self.memo[word] = min(forms)
        return key


def derivative_cost(poly, orbit):
    """Sum over contiguous factors v of their total coefficient b_v:
    positive part for a single letter, 2|b_v| for longer factors."""
    b = {}
    for w, c in poly.items():
        if c:
            for i in range(len(w)):
                for j in range(i + 1, len(w) + 1):
                    k = orbit(w[i:j])
                    b[k] = b.get(k, 0) + c
    return sum(max(c, 0) if len(k) == 1 else 2 * abs(c) for k, c in b.items())


def slope_certificate(path):
    """Return an exact rational upper bound on S_n = lim E*(n, infinity, 1-eps)/eps.

    A block (shape, words, rows) stores integer columns c. Its amplitudes are Y c,
    with Y the Young symmetrizer of the shape. The sum of the squares
    (sum_w (Yc)_w w)* (sum_w (Yc)_w w) is averaged over letter permutations. Averaging
    replaces the coefficient of u* v by one that depends only on its orbit, so
    <Yc, Yc> = <c, Y*Y c> is accumulated directly on the orbits.
    """
    data = json.loads(gzip.decompress(path.read_bytes()))
    n, a, b = data["n"], F(data["a"]), F(data["b"])
    require(a >= 0 and b >= 0, "negative multiplier")
    free, pinned = Orbits(False), Orbits(True)

    def block(entry, slack):
        words = [tuple(map(int, w)) for w in entry["words"]]
        rows, rank = entry["rows"], len(entry["rows"][0])
        require(len(words) == len(set(words)) == len(rows), "word list")
        require(all(len(r) == rank and all(type(v) is int for v in r) for r in rows), "integer data")
        require(all(0 <= c < n for w in words for c in w), "letters")
        require(all(p != q for w in words for p, q in zip(w, w[1:])), "words must be reduced")
        y = young_symmetrizer(n, int(slack), tuple(entry["shape"]))
        yy = adjoint_square(n, y)
        # Sums of the amplitudes over each parity class (test) or over all words (slack).
        sums = {}
        for w, row in zip(words, rows):
            here = Counter()
            for p, c in y.items():
                here[0 if slack else letter_parity([p[i] for i in w])] += c
            for k, c in here.items():
                if c:
                    old = sums.get(k, [0] * rank)
                    sums[k] = [s + c * v for s, v in zip(old, row)]
        out, memo = {}, {}
        for j, w in enumerate(words):
            images = Counter()
            for p, c in yy.items():
                images[tuple([p[i] for i in w])] += c
            images = [(z, c) for z, c in images.items() if c]
            for i in range(j + 1):
                g = sum(map(mul, rows[i], rows[j])) * (1 if i == j else 2)
                if not g:
                    continue
                for z, c in images:
                    x = reduced_product(words[i], z)
                    key = memo.get(x, 0)
                    if key == 0:
                        if slack:
                            key = (1, pinned(x))
                        else:
                            p = letter_parity(x)
                            if p == 0:
                                key = (0, free(x))
                            elif p & (p - 1):
                                key = None
                            else:           # move the odd letter to position 0
                                l = p.bit_length() - 1
                                key = (1, pinned(tuple([0 if i_ == l else l if i_ == 0 else i_ for i_ in x])))
                        memo[x] = key
                    if key is not None:
                        out[key] = out.get(key, 0) + g * c
        return sums, rank, out

    common, T, D = 0, Counter(), Counter()
    for entry in data["test"]:
        sums, rank, out = block(entry, False)
        zero = [0] * rank
        vectors = [sums.get(k, zero) for k in range(2**n)]
        require(all(v == vectors[0] for v in vectors), "parity-class sums differ")
        common += sum(v * v for v in vectors[0])
        for (kind, w), c in out.items():
            (D if kind else T)[w] += c
    N = 2**n * common
    require(N > 0 and sum(T.values()) == N and sum(D.values()) == n * N, "normalization")
    for entry in data["slack"]:
        sums, rank, out = block(entry, True)
        require(not any(sums.get(0, [])), "slack amplitudes must sum to zero")
        for (_, w), c in out.items():
            D[w] -= n * c
    lead = a + (n - 1) * b
    T = {w: F(c, N) for w, c in T.items()}
    D = {w: F(c, n * N) for w, c in D.items()}
    for w, c in (((), lead - 1), ((0,), -a), ((1,), -(n - 1) * b)):
        D[w] = D.get(w, F(0)) + c
    require(sum(D.values()) == 0, "the slack polynomial must vanish at the identity")
    delta = 2 * sum(abs(c) for w, c in T.items() if w)
    H = sum(len(w) * abs(c) for w, c in T.items())
    L = derivative_cost({w: -c for w, c in T.items()}, free)
    J = derivative_cost(D, pinned)
    require(delta <= F(1, 4), "normalization error too large")
    return n, (root(lead + L + J) + 2 * H) ** 2


def check_sos():
    stated = {3: F(2219733291, 10**9), 4: F(3162573823, 10**9), 5: F(4299978673, 10**9)}
    for n, bound in stated.items():
        m, value = slope_certificate(DATA / f"sos_n{n}.json.gz")
        require(m == n and value <= bound, f"slope bound for n = {n}")
        yield f"S_{n} <= {ceiling(value, 9)} <= {ceiling(bound, 9)}"


# --------------------------------------------------------------------------
# 2. Ratio of the limiting upper and lower bias curves
# --------------------------------------------------------------------------

def check_ratio():
    """Lower curve 1/(1+u) at lambda = L(u); upper curve from the marked construction.

    Both limiting curves are nonincreasing, so on a cell [u, v] the ratio is at most
    upper(L(u)) (1+v).
    """
    def L(u):
        return u * u / 4 + u / (2 * (1 + u))

    slope = F(42264, 10**5)
    require((1 - slope) ** 2 > F(1, 3), "rational replacement of 1 - 1/sqrt(3)")

    def upper_squared(lam):
        if lam <= 1:
            return (1 - slope * lam) ** 2
        k = 2 * lam.numerator // lam.denominator + 2
        c = 2 * lam / (k - 1) - 1
        require(-F(1, k - 1) <= c <= 0, "admissible correlation")
        return (k * (1 - c) + (k % 2) * c) / F(k * k)

    limit, worst, cells, u = F(161499, 10**5), F(0), 0, F(0)
    while u < 40:
        v = u + (F(1, 4000) if u < 4 else F(1, 200))
        r = upper_squared(L(u)) * (1 + v) ** 2
        require(r <= limit**2, f"ratio cell starting at u = {u}")
        worst, cells, u = max(worst, r), cells + 1, v
    yield f"t_+/t_- <= {ceiling(root(worst), 6)} <= 1.61499 on {cells} rational cells covering 0 <= u <= 40"
    # Tail. For lambda >= 1 the squared ratio is at most (49/48) R(u), and R decreases
    # once u^2 > 3u + 1, because R' has the sign of 1 + 3u - u^2.
    u = F(40)
    require(u * u > 3 * u + 1, "monotone tail")
    tail = F(49, 48) * 2 * (1 + u) ** 3 / (u**3 + u**2 + 4 * u + 2)
    require(tail < limit**2 and F(1618, 1000) ** 2 < F(1618, 1000) + 1, "tail bound")
    yield f"t_+/t_- <= {ceiling(root(tail), 6)} for u >= 40; 1.618 is below the golden ratio"


# --------------------------------------------------------------------------
# 3-5. Finite one-copy codes
# --------------------------------------------------------------------------

def check_pure_5_2():
    data = json.loads((DATA / "pure_5_2.json").read_text())
    words = [x for x in itertools.product((1, -1), repeat=5)]
    require(data["n"] == 5 and data["words"] == list(range(32)), "word order")
    states, weights = [], data["weights"]
    for v in data["vectors"]:
        square = sum(a * a + b * b for a, b in v)
        ray = [[((a * c + b * d), (b * c - a * d)) for c, d in v] for a, b in v]
        states.append([[F(z, square) for z in row] for row in realify(ray)])
    scale = data["scale"]
    tests = [[[F(z, scale) for z in row] for row in realify(a)] for a in data["tests"]]
    grand = sum(map(sum, weights))
    dual = [[F(z * grand, scale) for z in row] for row in realify(data["dual"])]
    separate, joint = code_bounds(words, states, tests, weights, dual)
    require(len(tests[0]) == 8, "two qubits")
    error = (1 - joint) / 2
    require(separate >= F(1, 2) and error >= F(38654260, 10**8) > F(3, 8), "violation at p = 3/4")
    yield f"pure (5,2), p = 3/4: worst error >= {floor_(error, 8)} > 3/8"


def check_mixed_3_2():
    data = json.loads((DATA / "mixed_3_2.json").read_text())
    den = data["den"]

    def matrix(m):
        return [[F(v, den) for v in row] for row in m]

    words = list(itertools.product((1, -1), repeat=3))
    separate, joint = code_bounds(words, [matrix(m) for m in data["states"]],
                                  [matrix(m) for m in data["tests"]],
                                  [[F(v, den) for v in row] for row in data["weights"]],
                                  matrix(data["dual"]))
    p = F(809, 1000)
    require(separate >= 2 * p - 1 and joint < (2 * p - 1) ** 2, "violation at p = 809/1000")
    yield (f"mixed (3,2), p = 809/1000: worst error >= {floor_((1 - joint) / 2, 8)}"
           f" > 2p(1-p) = {floor_(2 * p * (1 - p), 6)}")
    require(separate > F(61999, 10**5) and joint < F(61445, 10**5) ** 2, "interval")
    yield "the same code violates the bound for every b in [0.61445, 0.61999]"


def check_crossover():
    """Two bits, two qubits, b = 22/25: a code strictly below the first branch."""
    def circle(x):
        return (1 - x * x) / (1 + x * x), 2 * x / (1 + x * x)

    b = F(22, 25)
    w = root(1 - b * b, False)
    c, s = circle(F(46, 10**5))
    u, v = circle(F(2745, 10**7))
    z = v * s / b
    ell, den = u * c - b, b * b - w * w
    q = root(((b * ell + w * root(ell * ell - den * z * z, False)) / den) ** 2, False) - F(1, 10**18)
    r = root(q * q - z * z, False)
    lam = F(999080888, 10**9)

    def block(first, second):
        """[[a+c, d], [d, a-c]] for a I + c Z + d X in each two-dimensional block."""
        m = [[F(0)] * 4 for _ in range(4)]
        for k, (a_, c_, d_) in enumerate((first, second)):
            m[2 * k][2 * k], m[2 * k + 1][2 * k + 1] = a_ + c_, a_ - c_
            m[2 * k][2 * k + 1] = m[2 * k + 1][2 * k] = d_
        return m

    minus, plus = r - lam * (q - z), r + lam * (q + z)
    states = [block((F(1, 2), c / 2, s / 2), (q / 2, r / 2, z / 2)),
              block((0, 0, 0), (minus / 2, 0, -minus / 2)),
              block((0, 0, 0), (plus / 2, 0, plus / 2)),
              block((F(1, 2), -c / 2, s / 2), (q / 2, -r / 2, z / 2))]
    tests = [block((0, u, v), (0, w, -b)), block((0, u, -v), (0, w, b))]
    half = F(1, 2)
    weights = [[(1 + lam) / 2, (1 - lam) / 2], [half, half], [half, half], [(1 - lam) / 2, (1 + lam) / 2]]
    big = (lam * (1 + s) + (1 - s) / lam) / 2
    off = (lam * (1 + s) - (1 - s) / lam) / 2
    dual = block((big, 0, off), (r, 0, 0))
    words = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    separate, joint = code_bounds(words, states, tests, weights, dual)
    top = root(1 - b * b)          # (1-w)/(2-b-w) is decreasing in w
    branch = (1 - top) / (2 - b - top)
    require(separate >= b and branch - joint > F(13, 10**11), "crossover inequality")
    yield f"b = 22/25: simultaneous bias <= {ceiling(joint, 15)} < first branch {floor_(branch, 15)}"


# --------------------------------------------------------------------------
# 6. Pure and mixed feasibility at (58, 3, 11/21)
# --------------------------------------------------------------------------

def polynomial_product(a, b, limit):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            k = tuple(s + t for s, t in zip(i, j))
            if all(s <= t for s, t in zip(k, limit)):
                out[k] += x * y
    return out


def check_feasibility():
    dim, n, b = 8, 58, F(1, 21)
    require(2 * F(11, 21) - 1 == b, "bias")
    # rho_x = (I + b sum_i x_i P_i)/dim with distinct traceless Pauli matrices P_i. The
    # sum has trace zero and squared Hilbert-Schmidt norm dim*n, hence each eigenvalue
    # e satisfies e^2 <= (dim-1) n.
    paulis = [v for v in itertools.product(range(4), repeat=3) if any(v)]
    require(n <= len(set(paulis)) == dim**2 - 1, "number of Pauli matrices")
    require(b * b * (dim - 1) * n <= 1, "positivity of the mixed states")
    yield f"mixed (58,3), p = 11/21: feasible, (D-1)n = {(dim - 1) * n} <= 21^2 = 441"
    # Pure codes of any positive bias need at least 2^n strict sign patterns.
    limit = (dim - 1, dim - 1)
    start = Counter({(0, 0): 1})
    for _ in range(dim):
        start = polynomial_product(start, {(0, 0): 1, (1, 0): 1}, limit)
    for _ in range(dim - 1):
        start = polynomial_product(start, {(0, 0): 1, (0, 1): 1}, limit)
    total = 0
    for k in range(2 * dim - 1):
        total += comb(n, k) * start[limit]
        start = polynomial_product(start, {(1, 0): 1, (0, 1): 1}, limit)
    require(total == 261900012013076104 and total < 2**n, "sign-pattern count")
    yield f"pure (58,3): infeasible for every p > 1/2, sign patterns <= {total} < 2^58 = {2**n}"


# --------------------------------------------------------------------------
# 7a. Two-copy codes with a rotated dual
# --------------------------------------------------------------------------

N2, S2 = 26, 16
MASK2 = 65201469
LABELS2 = (7, 19, 2, 0, 25, 10, 18, 26, 21, 22, 20, 5, 14,
           15, 28, 27, 30, 9, 6, 16, 3, 11, 4, 8, 12, 24)
THETA = F(67, 100)
AMP_IN, AMP_OUT = THETA * N2 / S2, (1 - THETA) * N2 / (N2 - S2)
BETA = F(1, 2) / THETA
G_SQUARED = (1 - BETA**2) / (S2 - 1)
G_LOW = root(G_SQUARED, False)
H_OUT = F(226162, 10**6)
PAYOFF_SCALE, DUAL_SCALE = 10**12, 10**10


def times_t(u):
    """Multiplication by t in F_2[t]/(t^5 + t^2 + 1)."""
    return (u << 1) ^ (0b100101 if u & 16 else 0)


def cyclic_masks(n, base):
    return [((base << i) & ((1 << n) - 1)) | (base >> (n - i)) for i in range(n)]


def mask_statistics(labels, masks):
    """Counts of ordered mask pairs by intersection size and number of coloops."""
    require(len(labels) == len(set(labels)) and all(0 <= v < 32 for v in labels), "labels")
    require(sorted(map(times_t, range(32))) == list(range(32)), "matching map")
    require(sorted(times_t(u) ^ u for u in range(32)) == list(range(32)), "matching map plus one")
    planes = [sum(((u & v).bit_count() & 1) << i for i, u in enumerate(labels)) for v in range(1, 32)]
    out = Counter()
    for s, t in itertools.product(masks, repeat=2):
        both = s & t
        r = both.bit_count()
        values = [min(w, r - w) for w in ((p & both).bit_count() for p in planes)]
        require(min(values) > 0, "every intersection must have full rank")
        out[r, values.count(1)] += 1
    return out


def lin(*terms):
    return tuple(sum(c * m[j] for c, m in terms) for j in range(64))


def mat8(a, b):
    return tuple(sum(a[8 * i + k] * b[8 * k + j] for k in range(8)) for i in range(8) for j in range(8))


def tensor(x, y, z):
    return tuple(x[(i >> 2) * 2 + (j >> 2)] * y[(i & 2) + ((j >> 1) & 1)] * z[(i & 1) * 2 + (j & 1)]
                 for i in range(8) for j in range(8))


def positive_definite8(matrix):
    """Fraction-free elimination; each pivot is a leading principal minor."""
    m = [list(matrix[j:j + 8]) for j in range(0, 64, 8)]
    require(all(m[i][j] == m[j][i] for i in range(8) for j in range(i)), "matrix is not symmetric")
    previous = 1
    for j in range(8):
        a = m[j][j]
        if a <= 0:
            return False
        for k in range(j + 1, 8):
            for l in range(k, 8):
                m[k][l], remainder = divmod(m[k][l] * a - m[j][k] * m[j][l], previous)
                require(remainder == 0, "elimination")
        previous = a
    return True


ONE, FLIP, SIGN, TURN = (1, 0, 0, 1), (0, 1, 1, 0), (1, 0, 0, -1), (0, -1, 1, 0)
I8 = tensor(ONE, ONE, ONE)
KNOWN_1, KNOWN_2 = tensor(FLIP, ONE, ONE), tensor(ONE, FLIP, ONE)
GUESS_1, GUESS_2 = tensor(SIGN, ONE, ONE), tensor(ONE, SIGN, ONE)
SIDE_1, SIDE_2 = lin((-1, tensor(TURN, ONE, TURN))), lin((-1, tensor(ONE, TURN, TURN)))
REST = lin((-1, tensor(TURN, TURN, FLIP)))


def rotated_dual(r, ell, coefficients):
    """The common dual operator restricted to the eight-dimensional block with parameter ell."""
    ts = range(-r, r + 1, 2)
    zw, ab = mat8(GUESS_1, GUESS_2), mat8(KNOWN_1, KNOWN_2)
    spectral = {t: lin((0, I8), *[(1, mat8(lin((1, I8), (a, zw)), lin((1, I8), (b, REST))))
                                  for a, b in itertools.product((-1, 1), repeat=2) if a + ell * b == t])
                for t in ts}
    require(lin(*[(1, m) for m in spectral.values()]) == lin((4, I8)), "spectral resolution")
    basis = [mat8(spectral[t], lin((1, I8), (w, ab))) for w in (-1, 1) for t in ts]
    basis += [mat8(lin((1, spectral[t]), (int(t != 0), spectral[-t])), lin((1, KNOWN_1), (1, KNOWN_2)))
              for t in ts if t >= 0]
    require(len(basis) == len(coefficients) and all(type(c) is int for c in coefficients), "dual data")
    return lin(*zip(coefficients, basis))


def rotated_payoff(r, u, v, sign):
    """Integer rounding, with twelve unit errors, of the signed score operator."""
    d = S2 - r
    a, b = AMP_IN / (2 * S2), AMP_OUT / (2 * S2)
    terms = [(a, r, GUESS_1), (a, r, GUESS_2), (a, G_SQUARED * d * r, mat8(GUESS_1, KNOWN_2)),
             (a, G_SQUARED * d * r, mat8(GUESS_2, KNOWN_1))]
    cross = mat8(KNOWN_1, KNOWN_2)
    for t, axis, side, other, w in ((u, KNOWN_1, SIDE_1, KNOWN_2, 1), (v, KNOWN_2, SIDE_2, KNOWN_1, sign)):
        terms += [(b * t, F(1, d), axis), (b * t * H_OUT, 1, cross),
                  (b * w, F(d * d - t * t, d), side), (b * w * H_OUT, d * d - t * t, mat8(side, other))]
    out = []
    for c, square, m in terms:
        require(mat8(m, m) == I8, "Pauli term")
        c *= PAYOFF_SCALE
        k = int(c * root(square, False))
        require(max(0, abs(k) - 1) ** 2 <= c * c * square <= (abs(k) + 1) ** 2 and k * c >= 0, "rounding")
        out.append((k, m))
    require(len(out) == 12, "number of terms")
    return lin(*out)


def rotated_cost(r, coefficients):
    d, tests = S2 - r, 0
    payoffs = [rotated_payoff(r, u, v, s)
               for u, v, s in itertools.product(range(-d, d + 1, 2), range(-d, d + 1, 2), (-1, 1))]
    for ell in range((r - 1) % 2, r, 2):
        dual = rotated_dual(r, ell, coefficients)
        for m in payoffs:
            slack = lin((PAYOFF_SCALE // DUAL_SCALE, dual), (-8, m), (-8 * 12, I8))
            require(positive_definite8(slack), "dual inequality")
            tests += 1
    cost = sum(F(comb(r, k) * coefficients[half * (r + 1) + k], DUAL_SCALE * 2 ** (r + 1))
               for half in range(2) for k in range(r + 1))
    return cost, tests


def coloop_cost(first, second):
    """Closed-form bound for a mask pair whose intersection has one coloop, else None."""
    both = first & second
    r = both.bit_count()
    d = S2 - r
    ids = [t for t in range(N2) if first >> t & 1]
    common = [both >> t & 1 for t in ids]
    signs = []
    for w in range(1, 32):
        line = [(w & LABELS2[t]).bit_count() & 1 for t in ids]
        m = sum(map(mul, line, common))
        if m in (1, r - 1):
            signs.append([0 if q ^ int(m == r - 1) else (-1) ** (w & times_t(LABELS2[t])).bit_count()
                          for q, t in zip(line, ids)])
    if not signs:
        return None
    require(len(signs) == 1, "at most one coloop")

    def dot(x, y):
        return sum(map(mul, x, y))

    v = [AMP_IN if q else AMP_OUT for q in common]
    u = [a * (G_LOW if q else H_OUT) for a, q in zip(v, common)]
    w = [a * q for a, q in zip(u, signs[0])]
    f = dot(v, v)
    x0, z0 = dot(u, v) / f, dot(w, v) / f
    tt = d * (dot(u, u) / f - x0 * x0)
    cc = dot(w, w) / f - z0 * z0
    rr = d * (dot(u, w) / f - x0 * z0) ** 2
    den = 2 * (1 - d * x0 * x0 - z0 * z0)
    require(tt >= 0 and cc >= 0 and tt * cc >= rr and den > 0, "coloop estimate")
    # 100 units of 10^-20 pay for replacing g by its lower rational endpoint.
    return root(f) * (1 + (tt + cc + 2 * root(tt * cc - rr)) / den) / S2 + F(100, UNIT)


def check_two_copy():
    masks = cyclic_masks(N2, MASK2)
    require(len(LABELS2) == N2 and MASK2.bit_count() == S2 and len(set(masks)) == N2, "masks")
    pairs = {sum((m >> a) & (m >> b) & 1 for m in masks) for a in range(N2) for b in range(N2) if a != b}
    require(pairs == {9, 10}, "pair counts")
    least = min(1 - THETA * c * (1 - G_LOW) / S2 - (1 - THETA) * (S2 - c) * (1 - H_OUT) / (N2 - S2)
                for c in pairs)
    require(THETA * BETA == F(1, 2) and least > F(1, 2), "separate bias at p = 3/4")
    require(BETA**2 + (S2 - 1) * G_SQUARED == 1 and S2 * H_OUT**2 <= 1, "state positivity")
    stats = mask_statistics(LABELS2, masks)
    data = json.loads((DATA / "two_copy_dual.json").read_text())
    costs, tests = {}, 0
    for r in pairs:
        costs[r], count = rotated_cost(r, data[str(r)])
        tests += count
    total, coloops = F(0), 0
    for first, second in itertools.product(masks, repeat=2):
        if first != second:
            value = coloop_cost(first, second)
            coloops += value is not None
            total += costs[(first & second).bit_count()] if value is None else value
    require(coloops == sum(c for (r, t), c in stats.items() if t) == 100, "coloop pairs")
    d, half = 2 ** (S2 // 2), 2 ** (S2 // 2 - 1)

    def coincident(pure):
        def weight(t):
            return 1 + ((1, 1, -1, -1)[(t // 2) % 4] if pure else 0)
        return sum(weight(t) * root(comb(S2, (S2 + t) // 2) * comb(S2, (S2 + 2 - t) // 2))
                   for t in range(2 - S2, S2 + 1, 2)) / 2**S2

    prime, phases = 2053, 4 * (N2 - S2) * half
    require(is_prime(prime) and prime > S2 * half and phases > 2 * (prime - 1), "phase labels")
    require(3 * prime * phases <= 2**25, "suffix capacity")
    yield f"{tests} exact positive-definiteness tests for the common dual operators"
    stated = {False: (26, 23, F(37514058, 10**8)), True: (101, 48, F(37500250, 10**8))}
    for pure, (n, m, bound) in stated.items():
        bias = total / N2**2 + AMP_IN * coincident(pure) / (4 * N2)
        if pure:
            bias += AMP_IN * THETA / (N2 * half)
        dimension = N2 * 2 ** (N2 - S2) * d * 2 ** (25 * pure) + 2 ** ((n + 2) // 3)
        error = (1 - bias) / 2
        require(n == N2 + 75 * pure and dimension <= 2**m, "memory")
        require(error > bound > F(3, 8), "two-copy violation")
        yield f"two copies, {'pure' if pure else 'mixed'} ({n},{m}), p = 3/4: worst error >= {floor_(error, 8)} > 3/8"


# --------------------------------------------------------------------------
# 7b. Noisy visible bits: k = 3, ..., 10 copies
# --------------------------------------------------------------------------

NOISY = [  # copies, input bits, qubits, inactive and active mask probabilities
    (3, 112, 199, "0.44297", "0.560905"), (4, 303, 538, "0.432846", "0.552133"),
    (5, 719, 1275, "0.425128", "0.547982"), (6, 2080, 3686, "0.43105", "0.565184"),
    (7, 4824, 8547, "0.426258", "0.560719"), (8, 14681, 26009, "0.429643", "0.571177"),
    (9, 33507, 59360, "0.425471", "0.565956"), (10, 104207, 184609, "0.428004", "0.573638")]


def report_moments(l, u):
    """V_l and D_l: second moments of the posterior sign and of the fair-report ratio."""
    p = (1 + u) / 2
    v = d = F(0)
    for j in range(l + 1):
        a, c = p**j * (1 - p) ** (l - j), p ** (l - j) * (1 - p) ** j
        v += comb(l, j) * (a - c) ** 2 / (2 * (a + c))
        d += F(2 * comb(l, j), 4**l) / (a + c)
    return v, d


def syndrome_labels(n):
    """Any distinct labels are admissible; the weights used below are computed exactly."""
    if n <= 128:
        return list(range(n))
    labels = list(range(1 << (n - 1).bit_length()))
    Random(13579 + n).shuffle(labels)
    return labels[:n]


def syndrome_weights(n):
    """Multiset of the weights w_{jt} over j and nonzero t, by a Walsh transform."""
    size = 1 << (n - 1).bit_length()
    z = [0] * size
    for u in syndrome_labels(n):
        z[u] += 1
    require(max(z) == 1 and sum(z) == n, "labels must be distinct")
    a = 1
    while a < size:
        for i in range(0, size, 2 * a):
            for j in range(i, i + a):
                z[j], z[j + a] = z[j] + z[j + a], z[j] - z[j + a]
        a *= 2
    out = Counter()
    for t in z[1:]:
        c = (n - t) // 2
        require((n - t) % 2 == 0 and 0 < c < n, "affine span of the labels")
        out[c] += n - c
        out[n - c] += c
    return out


def noisy_dimension(n):
    """sum_s binom(n,s) 2^(n-s+ceil(s/2)) + 2^ceil(n/3), by a_n = 4 a_{n-1} - 2 a_{n-2}."""
    def times(a, b):
        return tuple(sum(a[2 * i + h] * b[2 * h + j] for h in range(2)) for i in range(2) for j in range(2))
    x, y, t = (1, 0, 0, 1), (4, -2, 1, 0), n
    while t:
        if t & 1:
            x = times(x, y)
        y = times(y, y)
        t >>= 1
    value = 4 * x[2] + x[3]
    if n < 500:
        require(value == sum(comb(n, s) << (n - s + (s + 1) // 2) for s in range(n + 1)), "recurrence")
    return value + (1 << ((n + 2) // 3))


def visible_sum(k, t, q, alpha, moments):
    return (alpha**2 / q) ** t * sum(
        comb(k - t, l) * (alpha**2 / q) ** (k - t - l) * ((1 - alpha) ** 2 / (1 - q)) ** l * moments[l][1]
        for l in range(k - t + 1))


def check_noisy_identity(k, n, q, alpha, b):
    """Enumerate the visible registers and compare with the closed formulas.

    At each position the register holds, for every copy, a mask symbol or a reported
    sign. The definition of the code gives the law P_j of the register for active
    position j. The formulas claim P_j = P_ref L_j R_j and determine the moments used
    in the bias bound.
    """
    labels, u = list(range(n)), b / (1 - q)
    bits = (n - 1).bit_length()
    require(bits == 2, "two-bit labels")

    def matching(v):
        return ((v & 1) << 1) | ((v >> 1) ^ (v & 1))

    symbols = list(itertools.product((None, 1, -1), repeat=k))
    moments = [report_moments(l, u) for l in range(k + 1)]

    def law(symbol, sign, rate, bias):
        out = F(1)
        for y in symbol:
            out *= rate if y is None else (1 - rate) * (1 + sign * y * bias) / 2
        return out

    given = {(s, x): law(s, x, q, u) for s in symbols for x in (1, -1)}
    active = {s: law(s, 1, alpha, F(0)) for s in symbols}
    reference = {s: (given[s, 1] + given[s, -1]) / 2 for s in symbols}
    mean = {s: (given[s, 1] - given[s, -1]) / (given[s, 1] + given[s, -1]) for s in symbols}
    z = sum(reference[s] * mean[s] ** 2 for s in symbols)
    require(z == sum(comb(k, l) * q ** (k - l) * (1 - q) ** l * moments[l][0] for l in range(k + 1)), "z")
    for j in range(n):
        others = [i for i in range(n) if i != j]
        words = [x for x in itertools.product((0, 1), repeat=n - 1)
                 if all(sum(bit * ((labels[i] ^ labels[j]) >> h & 1) for bit, i in zip(x, others)) % 2
                        == matching(labels[j]) >> h & 1 for h in range(bits))]
        require(len(words) == 2 ** (n - 1 - bits), "syndrome class")
        second = F(0)
        for register in itertools.product(symbols, repeat=n - 1):
            direct = F(0)
            for x in words:
                value = F(1)
                for bit, s in zip(x, register):
                    value *= given[s, -1 if bit else 1]
                direct += value / len(words)
            ref = F(1)
            for s in register:
                ref *= reference[s]
            fourier = F(0)
            for t in range(2**bits):
                term = F((-1) ** (t & matching(labels[j])).bit_count())
                for i, s in zip(others, register):
                    if (t & (labels[i] ^ labels[j])).bit_count() & 1:
                        term *= mean[s]
                fourier += term
            require(direct == ref * fourier, "register law")
            second += ref * fourier**2
        weights = [sum((t & (labels[i] ^ labels[j])).bit_count() & 1 for i in range(n)) for t in range(2**bits)]
        require(second == sum(z**w for w in weights), "second moment of the syndrome factor")
    for t in range(1, k + 1, 2):
        direct = sum(active[s] ** 2 / reference[s] for s in symbols if all(y is None for y in s[:t]))
        require(direct == visible_sum(k, t, q, alpha, moments), "active-position moment")


def noisy_bias_fourth(k, n, q, alpha, b):
    require(0 < q < 1 - b and b <= alpha < 1, "parameters")
    moments = [report_moments(l, b / (1 - q)) for l in range(k + 1)]
    z = sum(comb(k, l) * q ** (k - l) * (1 - q) ** l * moments[l][0] for l in range(k + 1))
    z = F(-(-z.numerator * 10**14 // z.denominator), 10**14)
    require(0 < z < 1, "posterior second moment")
    weights = syndrome_weights(n)
    if n <= 128:
        factor = 1 + sum(c * z**w for w, c in weights.items()) / n
    else:
        factor = 1 + ((1 << (n - 1).bit_length()) - 1) * z ** min(3000, min(weights))
    total = sum(F(comb(k, t) ** 2, comb((k - 1) // 2, (t - 1) // 2)) * (b / alpha) ** (2 * t)
                * visible_sum(k, t, q, alpha, moments) for t in range(1, k + 1, 2))
    return factor * total / n


def check_noisy():
    for k, n in ((1, 4), (2, 4), (3, 3)):
        check_noisy_identity(k, n, F(2, 5), F(3, 5), F(1, 2))
    yield "noisy-visible-bit identities hold exactly at (k,n) = (1,4), (2,4), (3,3)"
    b, stated = F(1, 2), {3: F(37519905, 10**8), 4: F(37502957, 10**8)}
    for k, n, m, q, alpha in NOISY:
        square = noisy_bias_fourth(k, n, F(q), F(alpha), b)
        require(noisy_dimension(n) <= 2**m, "memory")
        bias = root(square)
        require(square < b**4 and bias < F(1, 4), "violation")
        error = (1 - bias) / 2
        require(error > stated.get(k, F(3, 8)), "stated error")
        yield f"{k} copies, mixed ({n},{m}), p = 3/4: worst error >= {floor_(error, 8)}, 1/4 - bias >= {float(F(1, 4) - bias):.2e}"


# --------------------------------------------------------------------------
# 8. Tensor codes that save three qubits at b^2 = 1 - 3/n
# --------------------------------------------------------------------------

class Surd:
    """Matrices A + B sqrt(l) with rational A and B."""

    def __init__(self, l, a, b=None):
        self.l, self.a, self.b = l, a, b or [[F(0)] * len(a) for _ in a]

    def _new(self, a, b):
        return Surd(self.l, a, b)

    def __add__(self, o):
        return self._new([[x + y for x, y in zip(r, s)] for r, s in zip(self.a, o.a)],
                         [[x + y for x, y in zip(r, s)] for r, s in zip(self.b, o.b)])

    def scale(self, c):
        return self._new([[c * x for x in r] for r in self.a], [[c * x for x in r] for r in self.b])

    def __sub__(self, o):
        return self + o.scale(-1)

    def __matmul__(self, o):
        def times(x, y):
            columns = list(zip(*y))
            return [[sum(map(mul, r, c)) for c in columns] for r in x]
        aa, bb, ab, ba = times(self.a, o.a), times(self.b, o.b), times(self.a, o.b), times(self.b, o.a)
        return self._new([[x + self.l * y for x, y in zip(r, s)] for r, s in zip(aa, bb)],
                         [[x + y for x, y in zip(r, s)] for r, s in zip(ab, ba)])

    def transpose(self):
        return self._new([list(r) for r in zip(*self.a)], [list(r) for r in zip(*self.b)])

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b


def check_tensor():
    """The projected signed cube. On l bits put S = S_1 + ... + S_l with S_i flipping bit i
    with alternating signs, so that S^2 = l, and Pi = (1 + S/sqrt(l))/2. The encodings are
    the normalized vectors sqrt(2) Pi e_x in the range of Pi, of dimension 2^(l-1)."""
    for l in (2, 3):
        size, b2 = 2**l, F(l - 1, l)

        def bit(v, i):
            return v >> i & 1

        diag = [Surd(l, [[F((-1) ** bit(x, i)) if x == y else F(0) for y in range(size)] for x in range(size)])
                for i in range(l)]
        flips = [Surd(l, [[F((-1) ** (y & ((1 << i) - 1)).bit_count()) if x == y ^ (1 << i) else F(0)
                           for y in range(size)] for x in range(size)]) for i in range(l)]
        one = Surd(l, identity(size))
        total = flips[0]
        for f in flips[1:]:
            total = total + f
        require(total @ total == one.scale(l), "S^2 = l")
        # S/sqrt(l) = (S/l) sqrt(l)
        pi = one.scale(F(1, 2)) + Surd(l, [[F(0)] * size for _ in range(size)],
                                       [[v / (2 * l) for v in r] for r in total.a])
        require(pi @ pi == pi and pi.transpose() == pi, "projection")
        require(trace(pi.a) == 2 ** (l - 1) and trace(pi.b) == 0, "rank")
        for x in range(size):
            require(pi.a[x][x] == F(1, 2) and pi.b[x][x] == 0, "norm of the encoding")
        compressed = [pi @ z @ pi for z in diag]
        for i, c in enumerate(compressed):
            require(c @ c == pi.scale(b2), "the tests c_i/b are reflections on the range")
            for x in range(size):   # <v_x, c_i v_x> = 2 (Pi Z_i Pi)_{xx} = x_i b^2
                require(2 * c.a[x][x] == (-1) ** bit(x, i) * b2 and c.b[x][x] == 0, "separate bias b")
        # Converse: for the uniform prior the operator for output y is a multiple of
        # sum_i y_i c_i = l Pi - 2 Pi N_y Pi, N_y the distance from y. An explicit sum
        # of squares proves 2 Pi N_y Pi >= Pi, hence simultaneous bias at most b^2.
        for y in range(size):
            hop = []
            for i in range(l):
                wrong = (one - diag[i].scale((-1) ** bit(y, i))).scale(F(1, 2))
                hop.append((one - wrong) @ flips[i] @ wrong)
            distance = Surd(l, [[F(0)] * size for _ in range(size)])
            squares = distance
            for i in range(l):
                distance = distance + hop[i].transpose() @ hop[i]
                for j in range(i):
                    diff = hop[i] - hop[j]
                    squares = squares + diff.transpose() @ diff
            require(distance == Surd(l, [[F((x ^ y).bit_count()) if x == z else F(0) for z in range(size)]
                                         for x in range(size)]), "distance operator")
            left = (pi @ distance @ pi).scale(2) - pi
            require(left == (pi @ squares @ pi).scale(F(2, l)), "sum of squares")
        n, m = 3 * l, 3 * (l - 1)
        require(b2 == 1 - F(3, n) and m == n - 3, "tensor parameters")
        yield f"pure ({n},{m}) at b^2 = {b2}: worst error exactly {(1 - b2) / 2} = 3/(2n) = 2p(1-p)"


# --------------------------------------------------------------------------

CHECKS = {
    "sos": ("Sum-of-squares upper bounds on fixed-length slopes", check_sos),
    "ratio": ("Ratio of the limiting bias curves", check_ratio),
    "pure52": ("Pure (5,2) code with Gaussian integer entries", check_pure_5_2),
    "mixed32": ("Rational mixed (3,2) code", check_mixed_3_2),
    "crossover": ("Two-bit, two-qubit crossover at b = 22/25", check_crossover),
    "feasibility": ("Pure and mixed feasibility at (58,3,11/21)", check_feasibility),
    "twocopy": ("Two-copy codes at p = 3/4", check_two_copy),
    "noisy": ("Codes for 3 to 10 copies at p = 3/4", check_noisy),
    "tensor": ("Tensor codes saving three qubits", check_tensor),
}


def main(arguments):
    if arguments == ["--list"]:
        for key, (title, _) in CHECKS.items():
            print(f"{key:12s} {title}")
        return 0
    unknown = [a for a in arguments if a not in CHECKS]
    if unknown:
        print("unknown check:", ", ".join(unknown))
        return 2
    failures, begin = 0, time.perf_counter()
    for key in arguments or CHECKS:
        title, function = CHECKS[key]
        start = time.perf_counter()
        print(f"[{key}] {title}", flush=True)
        try:
            for line in function():
                print("   ", line, flush=True)
            print(f"    PASS ({time.perf_counter() - start:.2f} s)", flush=True)
        except (CertificateError, KeyError, ValueError, TypeError, OSError, IndexError, ZeroDivisionError) as error:
            failures += 1
            print(f"    FAIL {type(error).__name__}: {error}", flush=True)
    count = len(arguments or CHECKS)
    print(f"{count - failures} of {count} checks passed, {failures} failures,"
          f" {time.perf_counter() - begin:.1f} s")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
