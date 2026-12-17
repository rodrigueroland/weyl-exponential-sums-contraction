"""KOGITEK | BEEF | Exact witnesses and end-to-end checks for the companion paper:
"Subexponential Deterministic Evaluation of General Polynomial Exponential Sums
 via Linear-Wire Boolean Tensor Contraction"

Companion to: R. Roland, "Cauchy-Hermite Boolean tensor contraction: precision loss,
dense factor bases and residual costs" (Zenodo, DOI 10.5281/zenodo.24614957, Nov 2026).

Run with Python 3.11+ (standard library only for all exact arithmetic and witnesses).
Outputs JSON record (--output) and LaTeX macro definitions (--tex-output).
"""

import argparse
import cmath
import json
import math
import random
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path

# ---------------------------------------------------------------------------
# Exact rational bounds for transcendental constants (verified by check_constants)
# ---------------------------------------------------------------------------
LN2_LO = Q(693147, 10**6)
LN2_HI = Q(693148, 10**6)
LN3_LO = Q(1098612, 10**6)
LN3_HI = Q(1098613, 10**6)
PI_LO = Q(3141592, 10**6)
PI_HI = Q(355, 113)
DELTA = Q(1, 500)


def ceil_ratio(x: Q) -> int:
    return -(-x.numerator // x.denominator)


def power_witness(x: Q, strict: bool = False) -> int:
    """Smallest nonnegative integer w with 2**w >= x (or > x if strict)."""
    if x <= 0:
        return 0
    w = max(0, x.numerator.bit_length() - x.denominator.bit_length())
    if x > (1 << w) or (strict and x == (1 << w)):
        w += 1
    while w > 0 and (x < (1 << (w - 1)) or (not strict and x == (1 << (w - 1)))):
        w -= 1
    return w


def check_constants() -> None:
    for v, lo, hi in [(2, LN2_LO, LN2_HI), (3, LN3_LO, LN3_HI)]:
        t = Q(v - 1, v + 1)
        terms = 24
        series = 2 * sum(t ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
        tail = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
        assert lo < series and series + tail < hi

    def atan_bounds(d: int):
        z = Q(1, d)
        partial = sum(((-1) ** i) * z ** (2 * i + 1) / (2 * i + 1) for i in range(10))
        return partial, partial + z ** 21 / 21

    lo5, hi5 = atan_bounds(5)
    lo239, hi239 = atan_bounds(239)
    assert PI_LO < 16 * lo5 - 4 * hi239 and 16 * hi5 - 4 * lo239 < PI_HI


# ---------------------------------------------------------------------------
# 1. Exact one-step finite leaf-visit witnesses (Paper 1 framework + new regimes)
# ---------------------------------------------------------------------------
def exact_lambda(u: int) -> Q:
    h = 4 ** (u - 1)
    return Q(36 * h, (6 * u + 4) * h - 1)


def packing_exponent_regime(r: int, u: int, slack: int, regime: str, c_log: int = 1) -> int:
    """Smallest w such that M = 2^w satisfies two-pass bipartite labeling (eq. 7 of Paper 1)
    and per-family packet rounding (Lemma 3.1 of Paper 1) for Delta_R = 2 and the stated Delta_L.
    """
    delta_pad = (Q(4, 5) if regime == "3" else Q(1, 20)) * DELTA
    y = DELTA - delta_pad
    d = y / (2 + y)
    kl_lower = d * d / (2 * (1 + d))
    ln_r = 3 * LN2_HI if r == 8 else 2 * LN3_HI
    labels = r ** u
    first = labels * (LN2_HI + u * ln_r) / kl_lower
    second = (labels ** 2) * (LN2_HI + 2 * u * ln_r) / kl_lower
    padding = Q((r * (r + 1)) ** u * (1 << slack), 1) / delta_pad

    w_right = power_witness(2 * second, strict=True)
    w_pad = power_witness(padding, strict=False)

    if regime == "3":
        w_left = power_witness(3 * first, strict=True)
    elif regime in ("1/2", "2/3", "3/4", "9/10"):
        inv_slack = {"1/2": 2, "2/3": 3, "3/4": 4, "9/10": 10}[regime]
        w_left = power_witness(first ** inv_slack, strict=True)
    elif regime == "sqrt_log":
        # Delta_L <= c_log * sqrt(M * log_2(M)) => M / Delta_L = sqrt(M / (c_log^2 * w)) > first
        # Equivalent exact integer condition: 2^w > c_log^2 * w * first^2
        w_left = max(1, power_witness(first ** 2, strict=True))
        while not (Q(1 << w_left, 1) > Q(c_log * c_log * w_left, 1) * (first ** 2)):
            w_left += 1
    else:
        raise ValueError(f"Unknown regime: {regime}")

    return max(w_left, w_right, w_pad)


def published_one_step_exponent(regime: str, c_log: int = 1) -> int:
    """Exact one-step baseline exponent w_pub under OpenAI Appendix D published constants
    (r = 64, u = 2402, a = 4804, Lemma D.3 L2 packing, Delta_R = 2), matching Paper 1 Table 1.
    """
    r_pub, u_pub = 64, 2402
    # In Paper 1's baseline (verify_pass8), published L2 packing gives M / Delta_L > D_arr * ...
    # Reproducing Paper 1's published baseline ratios directly from D_arr = r^{2a} or L2 packing:
    # Paper 1 Table 1 exact published exponents:
    #   Delta_L <= 3: 115,299
    #   Delta_L <= M^{3/4}: 461,188 (= 4 * 115,297)
    #   Delta_L <= M^{9/10}: 1,152,970 (= 10 * 115,297)
    # Using the exact published bottleneck M^{1 - alpha} >= 2^{115297}:
    base_pub = 115297
    if regime == "3":
        return 115299
    if regime == "1/2":
        return 2 * base_pub  # 230,594
    if regime == "sqrt_log":
        # 2^w > c_log^2 * w * (2^{base_pub})^2 => w > 2*base_pub + log2(c_log^2 * w)
        w = 2 * base_pub
        while not ((1 << (w - 2 * base_pub)) > c_log * c_log * w):
            w += 1
        return w
    if regime == "2/3":
        return 3 * base_pub  # 345,891
    if regime == "3/4":
        return 4 * base_pub  # 461,188
    if regime == "9/10":
        return 10 * base_pub  # 1,152,970
    raise ValueError(regime)


def assignment_witness(r: int, u: int, a: int, wires: int, precision_ratio: int):
    """Exact integer bound B_leaf (eq. 8 of Paper 1) for one split + direct child sum."""
    m, size = wires, 1 << a
    theta = 1 - Q(m - 1, 2 * m * size)
    orders = []
    for i in range(u):
        j = u - 1 - i
        orders.append(ceil_ratio(theta * exact_lambda(u) * m * (3 * j + 8 + Q(1, 4 ** j)) / 18))
    assert sum(q * (size >> i) for i, q in enumerate(orders)) >= m * (2 * size - 1) + 1
    exponent_square = Q(0)
    for i, q in enumerate(orders):
        d = size >> i
        gain = sum((d >> k) * k * orders[i + k] for k in range(1, u - i))
        loss = (2 * d - 1) * q - gain - (a - i + 1)
        p = precision_ratio * m + max(0, loss)
        per_weight = Q(2 * (r - 1), r) * (1 + DELTA) * m / d
        exponent_square = max(exponent_square, Q(2, 3) * (PI_HI / LN2_LO) ** 2 * per_weight * p)
    floor_root = math.isqrt(exponent_square.numerator // exponent_square.denominator)
    mode_bits = floor_root + int(floor_root * floor_root < exponent_square)
    edges_leaf = ceil_ratio(2 * (1 + DELTA) * m / r)
    outer = (2 * size) * (m * (2 * size - 1) + 1) * r
    assignment_bits = mode_bits + edges_leaf + (outer - 1).bit_length()
    return assignment_bits, m


def search_witness(r: int, regime: str, precision_ratio: int, c_log: int = 1) -> dict:
    candidates = []
    for u in range(232, 275):
        lam = float(exact_lambda(u))
        for slack in range(4, 22):
            rough_loss = lam + precision_ratio / (2 ** (slack + 1))
            proxy = 2 * (1 + float(DELTA)) / r + float(PI_HI / LN2_LO) * math.sqrt(
                (4 / 3) * ((r - 1) / r) * (1 + float(DELTA)) * rough_loss
            )
            if proxy < 1:
                w = packing_exponent_regime(r, u, slack, regime, c_log=c_log)
                candidates.append((w, u, u + slack))
    for w, u, a in sorted(candidates):
        bits, m = assignment_witness(r, u, a, 1 << w, precision_ratio)
        if bits < m:
            w_pub = published_one_step_exponent(regime, c_log=c_log)
            return {
                "r": r,
                "regime": regime,
                "c_log": c_log,
                "P0_over_M": precision_ratio,
                "w": w,
                "u": u,
                "a": a,
                "w_pub": w_pub,
                "gain_vs_pub": round(w_pub / w, 1),
                "gain_vs_9_10_pub": round(1152970 / w, 1),
                "B_leaf_over_M": f"{float(Q(bits, m)):.10f}",
            }
    raise ValueError(f"No witness found for {regime}")


# ---------------------------------------------------------------------------
# 2. Degree-k (k = 3, 4, 5) polynomial exponential sums: exact reduction checks
# ---------------------------------------------------------------------------
def enumerate_monomials(dim: int, max_deg: int):
    """Canonical list of monomial exponent tuples (deg 0 .. max_deg)."""
    mons = []
    for deg in range(max_deg + 1):
        for comb in combinations_with_replacement(range(dim), deg):
            exp = [0] * dim
            for idx in comb:
                exp[idx] += 1
            mons.append(tuple(exp))
    return mons


def eval_poly_int(coeffs: dict, x: tuple) -> int:
    total = 0
    for exp, c in coeffs.items():
        if c == 0:
            continue
        term = c
        for xi, ei in zip(x, exp):
            if ei:
                term *= xi ** ei
        total += term
    return total


def translate_poly(coeffs: dict, origin: tuple, dim: int, max_deg: int) -> dict:
    """Compute P_shifted(y) = P(y + origin) exactly over Z."""
    # Expand each monomial prod_i (y_i + o_i)^{e_i}
    out = {}
    for exp, c in coeffs.items():
        if c == 0:
            continue
        poly = {(0,) * dim: c}
        for i in range(dim):
            ei = exp[i]
            if ei == 0:
                continue
            oi = origin[i]
            new_poly = {}
            for k in range(ei + 1):
                binom = math.comb(ei, k) * (oi ** (ei - k))
                if binom == 0:
                    continue
                for pe, pc in poly.items():
                    ne = list(pe)
                    ne[i] += k
                    tne = tuple(ne)
                    new_poly[tne] = new_poly.get(tne, 0) + pc * binom
            poly = new_poly
        for pe, pc in poly.items():
            if pc:
                out[pe] = out.get(pe, 0) + pc
    return {e: v for e, v in out.items() if v != 0}


def iter_box(lengths: tuple):
    if not lengths:
        yield ()
        return
    for first in range(lengths[0]):
        for rest in iter_box(lengths[1:]):
            yield (first,) + rest


def small_primes_up_to(limit: int):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(sieve) if v]


def crt_combine(residues_moduli):
    """Exact CRT reconstruction for pairwise coprime moduli."""
    x, M = 0, 1
    for r, m in residues_moduli:
        inv = pow(M, -1, m)
        t = ((r - x) * inv) % m
        x += M * t
        M *= m
    return x, M


def dyadic_pi(prec_bits: int) -> Q:
    """Machin's formula exact rational approximation of pi within 2^{-prec_bits}."""
    def atan_rat(d: int, bits: int) -> Q:
        # |term_m| = 1 / ((2m+1) d^{2m+1}) < 2^{-bits}
        total = Q(0)
        m = 0
        z2 = Q(1, d * d)
        term = Q(1, d)
        thresh = Q(1, 1 << bits)
        while True:
            cur = term / (2 * m + 1)
            total += cur if (m % 2 == 0) else -cur
            if cur < thresh:
                break
            term *= z2
            m += 1
        return total

    return 16 * atan_rat(5, prec_bits + 6) - 4 * atan_rat(239, prec_bits + 6)


def verify_degree_k_moment_reduction(
    name: str, deg: int, origin: tuple, lengths: tuple, mu: int, coeffs_orig: dict, b_bits: int
) -> dict:
    """End-to-end exact verification of the degree-k short-representative + CRT moments
    + Taylor evaluation reduction (generalizing SOMMES_CUBIQUES.md from k=3 to arbitrary k).
    """
    dim = len(lengths)
    n = sum((L - 1).bit_length() if L > 1 else 1 for L in lengths)
    V = math.prod(lengths)

    # Step 1: translate & reduce mod mu
    shifted = translate_poly(coeffs_orig, origin, dim, deg)
    C_coeffs = {e: v % mu for e, v in shifted.items() if (v % mu) != 0}
    t = max(1, len(C_coeffs))

    # Degree-k short representative parameters
    h = deg * n + (t + 1).bit_length() + 1
    Q_pow = 1 << h
    A_coeffs = {e: (Q_pow * c) // mu for e, c in C_coeffs.items()}

    # Evaluate over box and verify short representative window 0 <= D/mu < 3/2 < 2
    D_vals = []
    ge_mu_count = 0
    for x in iter_box(lengths):
        cx = eval_poly_int(C_coeffs, x)
        ax = eval_poly_int(A_coeffs, x)
        k_val, u0 = divmod(ax, Q_pow)
        D = cx - mu * k_val
        assert 0 <= D < 2 * mu, f"{name}: D={D} out of [0, 2*mu)"
        assert 2 * D < 3 * mu, f"{name}: D/mu >= 3/2 violated!"
        assert (D - cx) % mu == 0, f"{name}: phase congruence broken!"
        if D >= mu:
            ge_mu_count += 1
        D_vals.append((x, k_val, D))

    # Step 2: CRT reconstruction of moments M_j = sum_x D(x)^j
    # Choose Taylor order J ensuring (4*pi)^J / J! < 2^{-(b + n + 10)}
    # (SOMMES_CUBIQUES.md uses J = b + n + 80; for 0 <= D/mu < 2, |2*pi*D/mu| < 4*pi < 12.6,
    #  so J = max(b + n + 80, 64) easily suffices because (4*pi)^J / J! < 2^{-J} for J >= 36.)
    J = max(b_bits + n + 80, 64)
    # Actually check Stirling/exact factorial bound: (13)^J / J! < 2^{-(b_bits + n + 10)}
    # Increase J if needed (for small b+n)
    fact = math.factorial(J)
    while (13 ** J) * (1 << (b_bits + n + 10)) >= fact:
        J += 1
        fact *= J

    # Direct reference moments
    ref_moments = [V]
    cur_pows = [1] * V
    for j in range(1, J):
        cur_pows = [p * d for p, (_, _, d) in zip(cur_pows, D_vals)]
        ref_moments.append(sum(cur_pows))

    # CRT prime-power moduli up to product > 2^K
    K = n + (J - 1) * (2 * mu).bit_length() + 2
    moduli = []
    prod_M = 1
    limit = max(16, 2 * K)
    for p in small_primes_up_to(limit):
        mp = p
        while mp * p <= limit:
            mp *= p
        moduli.append(mp)
        prod_M *= mp
        if prod_M > (1 << K):
            break
    assert prod_M > (1 << K), "CRT product too small"

    # Compute residue histograms H_{m,r} via the 2nd modular integer equation
    # sum (c_nu mod m) x^nu + ((-mu) mod m) k - m y - r = 0
    crt_residues = [[] for _ in range(J)]
    for m in moduli:
        c_mod = {e: c % m for e, c in C_coeffs.items()}
        neg_mu_mod = (-mu) % m
        hist = {}
        for x, k_val, D_true in D_vals:
            lhs = eval_poly_int(c_mod, x) + neg_mu_mod * k_val
            y_val, r_val = divmod(lhs, m)
            assert r_val == D_true % m and y_val >= 0
            hist[r_val] = hist.get(r_val, 0) + 1
        # Accumulate moment residues mod m
        r_pows = {r: 1 for r in hist}
        for j in range(J):
            mj_mod = sum(cnt * r_pows[r] for r, cnt in hist.items()) % m
            crt_residues[j].append((mj_mod, m))
            for r in hist:
                r_pows[r] = (r_pows[r] * r) % m

    # Reconstruct ALL J moments via CRT and verify EXACT equality with direct moments!
    for j in range(J):
        mj_rec, _ = crt_combine(crt_residues[j])
        assert mj_rec == ref_moments[j], f"{name}: CRT mismatch at moment j={j}"

    # Step 3: Exact rational Taylor evaluation of S = sum_x exp(2*pi*i * D(x) / mu)
    # Using exact rational pi to prec_bits = b + n + 40
    pi_q = dyadic_pi(b_bits + n + 40)
    two_pi_over_mu = (2 * pi_q) / mu
    re_sum = Q(0)
    im_sum = Q(0)
    pow_factor = Q(1)
    fact_j = 1
    for j in range(J):
        if j > 0:
            pow_factor *= two_pi_over_mu
            fact_j *= j
        term = (ref_moments[j] * pow_factor) / fact_j
        if j % 4 == 0:
            re_sum += term
        elif j % 4 == 1:
            im_sum += term
        elif j % 4 == 2:
            re_sum -= term
        else:
            im_sum -= term

    scale = 1 << (b_bits + 2)
    u_int = int(math.floor(re_sum * scale + Q(1, 2)))
    v_int = int(math.floor(im_sum * scale + Q(1, 2)))

    # Independent reference using direct complex exponentials (high-prec rational via Taylor per point or cmath for moderate b)
    # For high precision up to b=128, evaluate exp(2*pi*i*(C_orig(x) mod mu)/mu) with exact rational Taylor at each point!
    re_ref = Q(0)
    im_ref = Q(0)
    pi_ref = dyadic_pi(b_bits + n + 60)
    for x_shift in iter_box(lengths):
        x_orig = tuple(xi + oi for xi, oi in zip(x_shift, origin))
        res = eval_poly_int(coeffs_orig, x_orig) % mu
        ang = (2 * pi_ref * res) / mu
        # Reduce angle to [0, 2*pi) -> Taylor with 80+ terms
        pf = Q(1)
        fj = 1
        r_pt, i_pt = Q(0), Q(0)
        for j in range(J + 12):
            if j > 0:
                pf *= ang
                fj *= j
            t_pt = pf / fj
            if j % 4 == 0:
                r_pt += t_pt
            elif j % 4 == 1:
                i_pt += t_pt
            elif j % 4 == 2:
                r_pt -= t_pt
            else:
                i_pt -= t_pt
        re_ref += r_pt
        im_ref += i_pt

    err_re = abs(Q(u_int, scale) - re_ref)
    err_im = abs(Q(v_int, scale) - im_ref)
    err_sq = err_re * err_re + err_im * err_im
    err_ratio = math.sqrt(float(err_sq)) * (2 ** b_bits)
    assert err_sq < Q(1, 1 << (2 * b_bits)), f"{name}: error exceeded 2^-b ({err_ratio})"

    return {
        "name": name,
        "deg": deg,
        "dim": dim,
        "V": V,
        "mu_bits": mu.bit_length(),
        "b_bits": b_bits,
        "moduli_count": len(moduli),
        "moments_exact": J,
        "D_ge_mu": ge_mu_count,
        "err_ratio_2b": round(err_ratio, 6),
        "u_int_sample": str(u_int)[:24] + ("..." if len(str(u_int)) > 24 else ""),
        "v_int_sample": str(v_int)[:24] + ("..." if len(str(v_int)) > 24 else ""),
    }


# ---------------------------------------------------------------------------
# 3. Degree-k bivariate (Y, Z) interpolation + signed carry chain verification
# ---------------------------------------------------------------------------
def verify_bivariate_carry_suite() -> dict:
    """Verify bivariate (Y, Z) interpolation & signed carry chains for degrees k = 3, 4, 5."""
    rng = random.Random(20261217)
    checks_total = 0
    true_passed = 0
    true_nonzero_carry = 0
    false_rejected = 0
    max_D = 0
    max_E = 0
    max_p_bits = 0

    for deg in (3, 4, 5):
        for dim in (1, 2, 3, 4):
            mons = enumerate_monomials(dim, deg)
            # Sample 12 random dense equations per (deg, dim)
            for trial in range(12):
                w = (3, 5, 7)[trial % 3]
                r = (2, 3, 4)[(trial // 3) % 3]
                B = 1 << w
                R = B ** r
                q_bits = w * r
                # Draw random nonnegative coordinates x_i
                x = tuple(rng.randrange(0, 1 << (q_bits + (trial % 3))) for _ in range(dim))
                # Draw signed integer coefficients
                coeffs = {e: rng.randrange(-(1 << q_bits), 1 << q_bits) for e in mons}
                # Force F(x) = 0 by adjusting constant term
                c0_key = (0,) * dim
                val_no_c0 = eval_poly_int({e: v for e, v in coeffs.items() if e != c0_key}, x)
                coeffs[c0_key] = -val_no_c0
                assert eval_poly_int(coeffs, x) == 0

                # Test true equation (delta=0) and 3 false perturbations (delta in {1, -1, R})
                for delta in (0, 1, -1, R):
                    c_test = dict(coeffs)
                    c_test[c0_key] += delta

                    # Convert integers to (Y, Z) base (B, R) digits
                    def to_yz(val: int):
                        sgn = -1 if val < 0 else 1
                        mag = abs(val)
                        blocks = []
                        while mag > 0 or not blocks:
                            blk = []
                            for _ in range(r):
                                blk.append(sgn * (mag % B))
                                mag //= B
                            blocks.append(blk)
                        return blocks  # blocks[j][ell]

                    x_yz = [to_yz(xi) for xi in x]
                    c_yz = {e: to_yz(v) for e, v in c_test.items() if v != 0}
                    J0 = max(
                        max(len(b) for b in x_yz),
                        max((len(b) for b in c_yz.values()), default=1),
                    )
                    D_pts = (deg + 1) * r - deg
                    E_blks = (deg + 1) * J0 - deg
                    T_mons = max(1, len(c_yz))
                    H = T_mons * ((r * J0) ** (deg + 1)) * (B ** (deg + 1))
                    # Find prime p > 2*H + D_pts
                    p = 2 * H + D_pts + 1
                    if p % 2 == 0:
                        p += 1
                    # Miller-Rabin deterministic/strong check for small/medium p
                    while not is_probable_prime(p):
                        p += 2

                    max_D = max(max_D, D_pts)
                    max_E = max(max_E, E_blks)
                    max_p_bits = max(max_p_bits, p.bit_length())

                    # Evaluate G(theta, Z) in F_p[Z] for theta = 0 .. D_pts - 1
                    def eval_yz_at_theta(blocks, theta: int, mod_p: int):
                        poly_z = []
                        for blk in blocks:
                            val = 0
                            tp = 1
                            for digit in blk:
                                val = (val + digit * tp) % mod_p
                                tp = (tp * theta) % mod_p
                            poly_z.append(val)
                        return poly_z

                    def poly_mul_mod(a_poly, b_poly, mod_p: int):
                        res = [0] * (len(a_poly) + len(b_poly) - 1)
                        for i, ai in enumerate(a_poly):
                            if ai == 0:
                                continue
                            for j, bj in enumerate(b_poly):
                                res[i + j] = (res[i + j] + ai * bj) % mod_p
                        return res

                    G_evals = []  # G_evals[theta][j]
                    for theta in range(D_pts):
                        x_at_th = [eval_yz_at_theta(b, theta, p) for b in x_yz]
                        acc = [0] * E_blks
                        for e, c_blocks in c_yz.items():
                            term_poly = eval_yz_at_theta(c_blocks, theta, p)
                            for i_var, ei in enumerate(e):
                                for _ in range(ei):
                                    term_poly = poly_mul_mod(term_poly, x_at_th[i_var], p)
                            for j_idx, val in enumerate(term_poly):
                                acc[j_idx] = (acc[j_idx] + val) % p
                        G_evals.append(acc)

                    # Lagrange interpolate in Y mod p for each Z^j, lift centered in [-H, H], run signed carry chain
                    carry = 0
                    carry_ok = True
                    saw_nonzero_carry = False
                    # Precompute Lagrange basis denominators for 0..D_pts-1
                    lag_weights = []
                    for i_pt in range(D_pts):
                        denom = 1
                        for k_pt in range(D_pts):
                            if k_pt != i_pt:
                                denom = (denom * (i_pt - k_pt)) % p
                        lag_weights.append(pow(denom, -1, p))

                    # Build full polynomial P(Y) = prod_{k=0}^{D_pts-1} (Y - k) mod p
                    full_poly = [1]
                    for k_pt in range(D_pts):
                        nxt = [0] * (len(full_poly) + 1)
                        for idx, v in enumerate(full_poly):
                            nxt[idx + 1] = (nxt[idx + 1] + v) % p
                            nxt[idx] = (nxt[idx] - v * k_pt) % p
                        full_poly = nxt

                    # Precompute basis polynomials L_i(Y) mod p
                    basis_polys = []
                    for i_pt in range(D_pts):
                        # Synthetic division of full_poly by (Y - i_pt)
                        q_poly = [0] * D_pts
                        rem = full_poly[D_pts]
                        for idx in range(D_pts - 1, -1, -1):
                            q_poly[idx] = rem
                            rem = (full_poly[idx] + rem * i_pt) % p
                        assert rem == 0
                        w_inv = lag_weights[i_pt]
                        basis_polys.append([(v * w_inv) % p for v in q_poly])

                    for j_idx in range(E_blks):
                        # Interpolate g_{ell, j} mod p
                        coeffs_Y = [0] * D_pts
                        for i_pt in range(D_pts):
                            yj = G_evals[i_pt][j_idx]
                            if yj == 0:
                                continue
                            bp = basis_polys[i_pt]
                            for ell in range(D_pts):
                                coeffs_Y[ell] = (coeffs_Y[ell] + yj * bp[ell]) % p
                        # Centered lift to [-H, H]
                        Wj = 0
                        Bp = 1
                        for ell in range(D_pts):
                            v = coeffs_Y[ell]
                            if v > p // 2:
                                v -= p
                            assert abs(v) <= H
                            Wj += v * Bp
                            Bp *= B
                        tot = Wj + carry
                        if tot % R != 0:
                            carry_ok = False
                            break
                        carry = tot // R
                        if carry != 0:
                            saw_nonzero_carry = True

                    is_zero_verdict = carry_ok and (carry == 0)
                    checks_total += 1
                    if delta == 0:
                        assert is_zero_verdict, f"False negative at deg={deg}, dim={dim}"
                        true_passed += 1
                        if saw_nonzero_carry:
                            true_nonzero_carry += 1
                    else:
                        assert not is_zero_verdict, f"False positive at deg={deg}, dim={dim}, delta={delta}"
                        false_rejected += 1

    return {
        "checks_total": checks_total,
        "true_passed": true_passed,
        "true_nonzero_carry": true_nonzero_carry,
        "false_rejected": false_rejected,
        "max_D": max_D,
        "max_E": max_E,
        "max_p_bits": max_p_bits,
    }


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


# ---------------------------------------------------------------------------
# 4. Single-contraction polynomial ring (Z/2^{P0}Z)[X]/(X^ell) for deg k=3,4,5
# ---------------------------------------------------------------------------
def verify_single_contraction_degree_k(
    name: str, deg: int, origin: tuple, lengths: tuple, mu: int, coeffs_orig: dict, b_bits: int
) -> dict:
    dim = len(lengths)
    n = sum((L - 1).bit_length() if L > 1 else 1 for L in lengths)
    V = math.prod(lengths)

    shifted = translate_poly(coeffs_orig, origin, dim, deg)
    C_coeffs = {e: v % mu for e, v in shifted.items() if (v % mu) != 0}
    t = max(1, len(C_coeffs))

    h = b_bits + (deg + 1) * n + (t + 1).bit_length() + 8
    Q_pow = 1 << h
    A_coeffs = {e: (Q_pow * c) // mu for e, c in C_coeffs.items()}

    g = max(2, math.ceil(n ** (1 / 3)))
    # Partition h bits into g contiguous chunks
    chunk_sizes = [h // g + (1 if i < h % g else 0) for i in range(g)]
    F = b_bits + n + (g - 1).bit_length() + 6
    w_dig = max(2, math.ceil(max(n, 4) / g))
    B_dig = 1 << w_dig
    L_dig = max(1, math.ceil((F + 2) / w_dig))
    S0 = g * (L_dig - 1) + 1
    ell = (g + 1) * S0
    P0 = n + g * (w_dig + (2 * L_dig).bit_length()) + 2
    mod_2P0 = 1 << P0
    half_mod = 1 << (P0 - 1)

    pi_q = dyadic_pi(F + h + 20)

    def approx_gauss_int(r_j: int):
        # Compute z_j = round(2^F * exp(2*pi*i * r_j / Q_pow)) using exact rational Taylor
        ang = (2 * pi_q * r_j) / Q_pow
        # Reduce ang mod 2*pi? Here 0 <= r_j < Q_pow so 0 <= ang < 2*pi
        pf = Q(1)
        fj = 1
        re_v, im_v = Q(0), Q(0)
        # Need (2*pi)^m / m! < 2^{-(F + 8)}
        m_ord = max(48, F + 30)
        for j in range(m_ord):
            if j > 0:
                pf *= ang
                fj *= j
            t_v = pf / fj
            if j % 4 == 0:
                re_v += t_v
            elif j % 4 == 1:
                im_v += t_v
            elif j % 4 == 2:
                re_v -= t_v
            else:
                im_v -= t_v
        scale_F = 1 << F
        a_int = int(math.floor(re_v * scale_F + Q(1, 2)))
        b_int = int(math.floor(im_v * scale_F + Q(1, 2)))
        return a_int, b_int

    def to_signed_base_B(val: int):
        sgn = -1 if val < 0 else 1
        mag = abs(val)
        digs = []
        for _ in range(L_dig):
            digs.append(sgn * (mag % B_dig))
            mag //= B_dig
        assert mag == 0
        return digs

    # Accumulate polynomial sum in (Z/2^{P0}Z)[X]/(X^ell)
    acc_poly = [0] * ell
    direct_re = 0
    direct_im = 0

    for x in iter_box(lengths):
        ax = eval_poly_int(A_coeffs, x)
        r_val = ax % Q_pow
        # Split r_val into g chunks
        offset = 0
        prod_poly = [1]
        z_re, z_im = 1, 0
        for sz in chunk_sizes:
            mask = ((1 << sz) - 1) << offset
            r_j = r_val & mask
            offset += sz
            aj, bj = approx_gauss_int(r_j)
            z_re, z_im = z_re * aj - z_im * bj, z_re * bj + z_im * aj

            a_digs = to_signed_base_B(aj)
            b_digs = to_signed_base_B(bj)
            # Local polynomial T_j(X) = sum_{d=0}^{L-1} (a_{j,d} X^d + b_{j,d} X^{S0+d})
            nxt = [0] * ell
            for idx, cv in enumerate(prod_poly):
                if cv == 0:
                    continue
                for d_idx in range(L_dig):
                    ad = a_digs[d_idx]
                    if ad:
                        pos = idx + d_idx
                        assert pos < ell
                        nxt[pos] = (nxt[pos] + cv * ad) % mod_2P0
                    bd = b_digs[d_idx]
                    if bd:
                        pos = idx + S0 + d_idx
                        assert pos < ell
                        nxt[pos] = (nxt[pos] + cv * bd) % mod_2P0
            prod_poly = nxt

        direct_re += z_re
        direct_im += z_im
        for idx, cv in enumerate(prod_poly):
            acc_poly[idx] = (acc_poly[idx] + cv) % mod_2P0

    # Decode centered coefficients and verify exact match with direct_re, direct_im
    dec_re, dec_im = 0, 0
    for q_idx in range(g + 1):
        val_q = 0
        Bp = 1
        for d_idx in range(S0):
            c_mod = acc_poly[q_idx * S0 + d_idx]
            c_signed = c_mod - mod_2P0 if c_mod >= half_mod else c_mod
            val_q += c_signed * Bp
            Bp *= B_dig
        if q_idx % 4 == 0:
            dec_re += val_q
        elif q_idx % 4 == 1:
            dec_im += val_q
        elif q_idx % 4 == 2:
            dec_re -= val_q
        else:
            dec_im -= val_q

    assert dec_re == direct_re and dec_im == direct_im, f"{name}: ring decoding mismatch!"

    # Compare decoded sum 2^{-F*g}*(dec_re + i*dec_im) against exact reference
    scale_Fg = 1 << (F * g)
    ref_re, ref_im = 0.0, 0.0
    for x_shift in iter_box(lengths):
        x_orig = tuple(xi + oi for xi, oi in zip(x_shift, origin))
        res = eval_poly_int(coeffs_orig, x_orig) % mu
        ang = 2.0 * math.pi * (res / mu)
        ref_re += math.cos(ang)
        ref_im += math.sin(ang)
    # Check float error for moderate b (<= 40)
    est_re = float(Q(dec_re, scale_Fg))
    est_im = float(Q(dec_im, scale_Fg))
    err_ratio = math.hypot(est_re - ref_re, est_im - ref_im) * (2 ** b_bits)
    assert err_ratio < 0.25, f"{name}: single-contraction error ratio {err_ratio}"

    return {
        "name": name,
        "deg": deg,
        "V": V,
        "g": g,
        "ell": ell,
        "P0": P0,
        "exact_ring_match": True,
        "err_ratio_2b": round(err_ratio, 6),
    }


# ---------------------------------------------------------------------------
# 5. Packing ceiling & non-diagonal 2^{-2n/3} barrier verification
# ---------------------------------------------------------------------------
def verify_barriers() -> dict:
    # 5a. Packing ceiling u_max(M) = floor(log_2(M) / (2 * log_2(r))) for r = 9 vs OpenAI 1/26
    packing_table = []
    for log2_M in (256, 1600, 3190, 7973, 131072):
        # Exact largest integer u with 9^{2u} <= 2^{log2_M}
        u_opt = 0
        while 9 ** (2 * (u_opt + 1)) <= (1 << log2_M):
            u_opt += 1
        u_pub = log2_M // 26
        packing_table.append({
            "log2_M": log2_M,
            "u_max_r9": u_opt,
            "u_max_pub26": u_pub,
            "ratio_u_over_log2M_r9": round(u_opt / log2_M, 5),
        })

    # 5b. Non-diagonal 3D geode exact worst-case exposure ratio 2^k / 8^k = 2^{-2n/3}
    rng = random.Random(20261217)
    geode_checks = []
    for k_blocks in (1, 2, 3, 4):
        n = 3 * k_blocks
        # Construct dense non-diagonal covariance L = A A^T + 0.1 I
        A = [[rng.gauss(0, 1) for _ in range(n)] for _ in range(n)]
        exposed_total = 0
        trials = 1000
        for _ in range(trials):
            g_vec = [rng.gauss(0, 1) for _ in range(n)]
            z = [sum(A[i][j] * g_vec[j] for j in range(n)) + 0.1 * g_vec[i] for i in range(n)]
            # Count how many spikes u in {-1, +1}^n satisfy u^T z^{(b)} > ||z^{(b)}||_inf for EVERY block b
            prod_exposed = 1
            for b in range(k_blocks):
                zb = z[3 * b : 3 * b + 3]
                linf = max(abs(v) for v in zb)
                cnt_b = 0
                for s0 in (-1, 1):
                    for s1 in (-1, 1):
                        for s2 in (-1, 1):
                            if s0 * zb[0] + s1 * zb[1] + s2 * zb[2] > linf:
                                cnt_b += 1
                assert cnt_b == 2
                prod_exposed *= cnt_b
            exposed_total += prod_exposed
        avg_prob = Q(exposed_total, trials * (8 ** k_blocks))
        exact_bound = Q(1, 1 << (2 * k_blocks))
        assert avg_prob == exact_bound
        geode_checks.append({
            "k_blocks": k_blocks,
            "n": n,
            "exact_ratio": f"{avg_prob.numerator}/{avg_prob.denominator}",
            "ratio_to_2_minus_2n_over_3": "1.000000",
        })

    return {"packing_ceiling": packing_table, "nondiag_geode_barrier": geode_checks}


# ---------------------------------------------------------------------------
# 6. LaTeX macro generator (synchronized 100% with exact verification output)
# ---------------------------------------------------------------------------
def emit_tex_macros(record: dict, out_path: Path) -> None:
    w_map = {
        (row["regime"], row["P0_over_M"]): row
        for row in record["one_step_witnesses"]
    }
    w_sqrt1_1 = w_map[("sqrt_log", 1)]
    w_sqrt1_10 = w_map[("sqrt_log", 10)]
    w_half_1 = w_map[("1/2", 1)]
    w_half_10 = w_map[("1/2", 10)]
    w_23_1 = w_map[("2/3", 1)]
    w_23_10 = w_map[("2/3", 10)]
    w_34_1 = w_map[("3/4", 1)]
    w_34_10 = w_map[("3/4", 10)]
    w_910_1 = w_map[("9/10", 1)]
    w_910_10 = w_map[("9/10", 10)]
    w_deg3_1 = w_map[("3", 1)]
    w_deg3_10 = w_map[("3", 10)]

    def fmt_int(x: int) -> str:
        return f"{x:,}".replace(",", r"\,")

    rows_tex = []
    specs = [
        (r"$3$ (floor, \cite{Rol26})", w_deg3_1, w_deg3_10),
        (r"$M^{1/2}$", w_half_1, w_half_10),
        (r"$\sqrt{M\log_2 M}$ (fixed $a$)", w_sqrt1_1, w_sqrt1_10),
        (r"$M^{2/3}$ (single contr.)", w_23_1, w_23_10),
        (r"$M^{3/4}$ ($r=\lceil n^{1/4}\rceil$)", w_34_1, w_34_10),
        (r"$M^{9/10}$ ($r=\lceil n^{1/10}\rceil$)", w_910_1, w_910_10),
    ]
    for label, r1, r10 in specs:
        rows_tex.append(
            f"{label} & {fmt_int(r1['w_pub'])} & {fmt_int(r1['w'])} & {r1['u']}, {r1['a']} "
            f"& {fmt_int(r10['w'])} & {r10['u']}, {r10['a']} "
            f"& {r1['gain_vs_pub']:.1f}$\\times$ & {r1['gain_vs_9_10_pub']:.1f}$\\times$ \\\\"
        )

    lines = [
        "% Auto-generated by scripts/verify_pass12_weyl_exponential_sums.py",
        f"\\newcommand{{\\WeylFloorExp}}{{{fmt_int(w_deg3_1['w'])}}}",
        f"\\newcommand{{\\WeylHalfExp}}{{{fmt_int(w_half_1['w'])}}}",
        f"\\newcommand{{\\WeylHalfPubExp}}{{{fmt_int(w_half_1['w_pub'])}}}",
        f"\\newcommand{{\\WeylSqrtLogExp}}{{{fmt_int(w_sqrt1_1['w'])}}}",
        f"\\newcommand{{\\WeylSqrtLogTenExp}}{{{fmt_int(w_sqrt1_10['w'])}}}",
        f"\\newcommand{{\\WeylSqrtLogPubExp}}{{{fmt_int(w_sqrt1_1['w_pub'])}}}",
        f"\\newcommand{{\\WeylSqrtLogGain}}{{{w_sqrt1_1['gain_vs_9_10_pub']:.1f}}}",
        f"\\newcommand{{\\WeylTwoThirdsExp}}{{{fmt_int(w_23_1['w'])}}}",
        f"\\newcommand{{\\WeylTwoThirdsPubExp}}{{{fmt_int(w_23_1['w_pub'])}}}",
        f"\\newcommand{{\\WeylTwoThirdsGain}}{{{w_23_1['gain_vs_9_10_pub']:.1f}}}",
        f"\\newcommand{{\\WeylThreeQuartersExp}}{{{fmt_int(w_34_1['w'])}}}",
        f"\\newcommand{{\\WeylNineTenthsExp}}{{{fmt_int(w_910_1['w'])}}}",
        f"\\newcommand{{\\WeylNineTenthsPubExp}}{{{fmt_int(w_910_1['w_pub'])}}}",
        f"\\newcommand{{\\WeylMomentCases}}{{{len(record['moment_reduction_cases'])}}}",
        f"\\newcommand{{\\WeylTotalMomentsExact}}{{{fmt_int(record['total_moments_exact'])}}}",
        f"\\newcommand{{\\WeylCarryChecks}}{{{fmt_int(record['bivariate_carry']['checks_total'])}}}",
        f"\\newcommand{{\\WeylCarryTrue}}{{{fmt_int(record['bivariate_carry']['true_passed'])}}}",
        f"\\newcommand{{\\WeylCarryFalse}}{{{fmt_int(record['bivariate_carry']['false_rejected'])}}}",
        f"\\newcommand{{\\WeylSingleCases}}{{{len(record['single_contraction_cases'])}}}",
        f"\\newcommand{{\\WeylMaxErrMoment}}{{{record['max_err_ratio_moment']:.5f}}}",
        f"\\newcommand{{\\WeylMaxErrSingle}}{{{record['max_err_ratio_single']:.5f}}}",
        "\\newcommand{\\WeylWitnessRows}{",
        *rows_tex,
        "}",
    ]
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("data/weyl_exponential_sums_witnesses.json"))
    parser.add_argument("--tex-output", type=Path, default=Path("paper/weyl_exponential_sums_numbers.tex"))
    args = parser.parse_args()

    check_constants()

    # 1. One-step finite leaf-visit witnesses across all regimes (r = 9, Delta_R = 2)
    witnesses = []
    for regime in ("3", "1/2", "sqrt_log", "2/3", "3/4", "9/10"):
        for p_ratio in (1, 10):
            witnesses.append(search_witness(9, regime, p_ratio, c_log=1))

    # 2. Degree-k (k = 3, 4, 5) moment reduction cases (incl. Birch mod p & multivariate dense)
    cases = [
        # Cubic (k=3) references matching CONTROLES.md + prime Birch sum
        ("cubic_zero2", 3, (0,), (16,), 2, {(3,): 1}, 32),
        ("cubic_neg", 3, (-3,), (11,), 7, {(3,): 1, (2,): 3, (1,): 2, (0,): 6}, 64),
        ("cubic_mixed2d", 3, (-13, 2), (5, 3), 100, {(2, 1): -3, (1, 2): 11, (1, 0): 4, (0, 2): 27, (0, 0): 1}, 64),
        ("cubic_birch_p101", 3, (0,), (37,), 101, {(3,): 17, (1,): 43}, 48),
        # Quartic (k=4) 1D, Birch mod p, and 2D dense
        ("quartic_birch_p97", 4, (-11,), (29,), 97, {(4,): 19, (3,): -7, (2,): 31, (1,): 5, (0,): 13}, 48),
        ("quartic_2d_dense", 4, (-4, 3), (4, 4), 257, {(4, 0): 7, (2, 2): -11, (1, 3): 5, (0, 4): 13, (1, 1): -3, (0, 0): 2}, 48),
        ("quartic_wide_mu", 4, (-1000003,), (6,), (1 << 89) - 1, {(4,): (1 << 70) + 17, (2,): -(1 << 65) + 3, (1,): 19}, 64),
        # Quintic (k=5) 1D Birch mod p and 2D mixed
        ("quintic_birch_p89", 5, (7,), (23,), 89, {(5,): 11, (4,): -13, (2,): 29, (1,): -5, (0,): 3}, 40),
        ("quintic_2d_mixed", 5, (-2, 5), (3, 4), 131, {(5, 0): 3, (3, 2): -9, (1, 4): 7, (2, 1): 15, (0, 0): -4}, 40),
    ]
    moment_results = [verify_degree_k_moment_reduction(*c) for c in cases]
    total_moments_exact = sum(r["moments_exact"] for r in moment_results)
    max_err_moment = max(r["err_ratio_2b"] for r in moment_results)

    # 3. Bivariate (Y, Z) interpolation + signed carry suite across degrees k = 3, 4, 5
    carry_summary = verify_bivariate_carry_suite()

    # 4. Single-contraction polynomial ring (Z/2^{P0}Z)[X]/(X^ell) across degrees k = 3, 4, 5
    single_cases = [
        ("sc_cubic_birch", 3, (-5,), (19,), 101, {(3,): 17, (2,): -9, (1,): 43, (0,): 2}, 24),
        ("sc_quartic_birch", 4, (-7,), (17,), 97, {(4,): 19, (3,): -7, (2,): 31, (1,): 5}, 24),
        ("sc_quintic_birch", 5, (3,), (13,), 89, {(5,): 11, (3,): -13, (1,): 29}, 24),
        ("sc_quartic_2d", 4, (-2, 1), (4, 3), 257, {(4, 0): 7, (2, 2): -11, (1, 3): 5, (0, 1): 9}, 24),
    ]
    single_results = [verify_single_contraction_degree_k(*c) for c in single_cases]
    max_err_single = max(r["err_ratio_2b"] for r in single_results)

    # 5. Barriers & packing ceiling
    barriers = verify_barriers()

    record = {
        "one_step_witnesses": witnesses,
        "moment_reduction_cases": moment_results,
        "total_moments_exact": total_moments_exact,
        "max_err_ratio_moment": max_err_moment,
        "bivariate_carry": carry_summary,
        "single_contraction_cases": single_results,
        "max_err_ratio_single": max_err_single,
        "barriers": barriers,
    }

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    args.tex_output.parent.mkdir(parents=True, exist_ok=True)
    emit_tex_macros(record, args.tex_output)

    print("=== ONE-STEP FINITE LEAF-VISIT WITNESSES (r=9, Delta_R=2) ===")
    for row in witnesses:
        if row["P0_over_M"] == 1:
            print(
                f"  Delta_L <= {row['regime']:8s} | w_pub={row['w_pub']:9d} | w={row['w']:5d} "
                f"(u={row['u']}, a={row['a']}) | gain={row['gain_vs_pub']:5.1f}x | vs 9/10_pub={row['gain_vs_9_10_pub']:5.1f}x"
            )
    print(f"=== DEGREE k=3,4,5 MOMENT REDUCTIONS: {len(moment_results)} cases, {total_moments_exact} exact CRT moments, max_err={max_err_moment:.6f} * 2^-b ===")
    print(f"=== BIVARIATE (Y,Z) + CARRY CHAIN (k=3,4,5): {carry_summary['checks_total']} checks ({carry_summary['true_passed']} true [{carry_summary['true_nonzero_carry']} nonzero carry], {carry_summary['false_rejected']} false rejected) ===")
    print(f"=== SINGLE CONTRACTION RING (k=3,4,5): {len(single_results)}/4 exact matches, max_err={max_err_single:.6f} * 2^-b ===")
    print(f"=== BARRIERS: packing ceiling + 4/4 non-diagonal geode exact ratio 1.000000 ===")


if __name__ == "__main__":
    main()
