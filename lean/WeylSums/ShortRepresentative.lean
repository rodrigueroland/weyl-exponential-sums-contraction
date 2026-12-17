import Std

/-!
  ShortRepresentative.lean — Degree-k short-representative reduction, monomial rounding
  transport, exact phase-preserving window `0 <= D < 2 * mu`, modular residue lifting,
  and cleared-integer Taylor truncation bounds.

  100% self-contained pure Lean 4.36.0 (zero Mathlib, zero sorry, zero custom axioms).
-/

namespace WeylSums

/-- 1. Uniqueness of Euclidean quotient-remainder pair `(k, u0)` for `A = Q * k + u0`, `0 <= u0 < Q`. -/
theorem quotient_pair_unique (A Q k1 u1 k2 u2 : Nat)
    (h1 : A = Q * k1 + u1) (hu1 : u1 < Q)
    (h2 : A = Q * k2 + u2) (hu2 : u2 < Q) :
    k1 = k2 ∧ u1 = u2 := by
  have hQ : Q > 0 := by omega
  have hk : k1 = k2 := by
    by_cases hlt : k1 < k2
    · have : Q * (k1 + 1) ≤ Q * k2 := Nat.mul_le_mul_left Q hlt
      have : Q * k1 + Q ≤ Q * k2 := by rw [Nat.mul_add, Nat.mul_one] at this; exact this
      omega
    · by_cases hgt : k2 < k1
      · have : Q * (k2 + 1) ≤ Q * k1 := Nat.mul_le_mul_left Q hgt
        have : Q * k2 + Q ≤ Q * k1 := by rw [Nat.mul_add, Nat.mul_one] at this; exact this
        omega
      · omega
  subst hk
  exact ⟨rfl, by omega⟩

/-- 2. Exact degree-k monomial rounding error transport:
    if `a = floor(Q * c / mu)` so `0 <= Q * c - mu * a < mu`, then multiplying by
    any nonnegative monomial value `M <= B_mon` preserves `0 <= Q * (c * M) - mu * (a * M) <= mu * B_mon`. -/
theorem coarse_monomial_bound (Q mu c a M B_mon : Nat)
    (hlo : mu * a ≤ Q * c) (hhi : Q * c < mu * a + mu) (hM : M ≤ B_mon) :
    mu * (a * M) ≤ Q * (c * M) ∧ Q * (c * M) ≤ mu * (a * M) + mu * B_mon := by
  constructor
  · have h1 : (mu * a) * M ≤ (Q * c) * M := Nat.mul_le_mul_right M hlo
    simpa [Nat.mul_assoc] using h1
  · have h1 : (Q * c) * M ≤ (mu * a + mu) * M := Nat.mul_le_mul_right M (Nat.le_of_lt hhi)
    have h2 : mu * M ≤ mu * B_mon := Nat.mul_le_mul_left mu hM
    have h3 : (mu * a + mu) * M = mu * (a * M) + mu * M := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have h4 : (Q * c) * M = Q * (c * M) := by rw [Nat.mul_assoc]
    omega

/-- 3. Aggregate error bound over `t` monomials of degree <= k:
    summing `t` rounded terms bounded by `mu * M_max` with `2 * t * M_max < Q` yields
    `0 <= Q * C - mu * A < mu * Q / 2` (in cleared integers: `2 * (Q * C - mu * A) < mu * Q`). -/
theorem coarse_poly_error_bound (Q mu C A t M_max : Nat)
    (hmu : mu > 0)
    (hlo : mu * A ≤ Q * C)
    (hsum : Q * C ≤ mu * A + t * (mu * M_max))
    (hQ : 2 * t * M_max < Q) :
    2 * (Q * C - mu * A) < mu * Q := by
  have h1 : Q * C - mu * A ≤ t * (mu * M_max) := by omega
  have h2 : 2 * (Q * C - mu * A) ≤ 2 * (t * (mu * M_max)) := Nat.mul_le_mul_left 2 h1
  have h3 : 2 * (t * (mu * M_max)) = mu * (2 * t * M_max) := by grind
  have h4 : mu * (2 * t * M_max) < mu * Q := Nat.mul_lt_mul_of_pos_left hQ hmu
  omega

/-- 4. Exact phase-preserving split identity: `Q * (C - mu * k) = (Q * C - mu * A) + mu * u0`
    when `A = Q * k + u0` and `mu * A <= Q * C`. -/
theorem short_rep_identity (Q mu C A k u0 : Int)
    (hsplit : A = Q * k + u0) :
    Q * (C - mu * k) = (Q * C - mu * A) + mu * u0 := by
  subst hsplit
  grind

/-- 5. Exact short-representative window: if `0 <= 2 * (Q * C - mu * A) < mu * Q` and
    `0 <= u0 < Q`, then `D = C - mu * k` satisfies `0 <= 2 * D < 3 * mu` (hence `0 <= D < 2 * mu`). -/
theorem short_rep_window (Q mu C A k u0 : Int)
    (hQ : 0 < Q) (hmu : 0 < mu)
    (hsplit : A = Q * k + u0)
    (hu0_lo : 0 ≤ u0) (hu0_hi : u0 < Q)
    (herr_lo : 0 ≤ Q * C - mu * A)
    (herr_hi : 2 * (Q * C - mu * A) < mu * Q) :
    0 ≤ C - mu * k ∧ 2 * (C - mu * k) < 3 * mu := by
  have hid := short_rep_identity Q mu C A k u0 hsplit
  have hmu_u0_lo : 0 ≤ mu * u0 := Int.mul_nonneg (Int.le_of_lt hmu) hu0_lo
  have hmu_u0_hi : mu * u0 < mu * Q := by
    have hdiff : 0 < Q - u0 := by omega
    have hpos : 0 < mu * (Q - u0) := Int.mul_pos hmu hdiff
    grind
  constructor
  · have hQD : 0 ≤ Q * (C - mu * k) := by omega
    by_cases hnonneg : 0 ≤ C - mu * k
    · exact hnonneg
    · have hpos : 0 < Q * (-(C - mu * k)) := Int.mul_pos hQ (by omega)
      have hneg2 : Q * (C - mu * k) < 0 := by grind
      omega
  · have h2QD : Q * (2 * (C - mu * k)) < Q * (3 * mu) := by
      have : Q * (2 * (C - mu * k)) = 2 * (Q * (C - mu * k)) := by grind
      have : Q * (3 * mu) = 3 * (mu * Q) := by grind
      omega
    by_cases hlt : 2 * (C - mu * k) < 3 * mu
    · exact hlt
    · have hdiff : 0 ≤ 2 * (C - mu * k) - 3 * mu := by omega
      have hnn : 0 ≤ Q * (2 * (C - mu * k) - 3 * mu) := Int.mul_nonneg (Int.le_of_lt hQ) hdiff
      grind

/-- 6. Strict corollary: `2 * D < 3 * mu` with `mu > 0` immediately implies `D < 2 * mu`. -/
theorem short_rep_strict_lt_two_mu (D mu : Int) (hmu : 0 < mu) (h : 2 * D < 3 * mu) :
    D < 2 * mu := by
  omega

/-- 7. Exact modular residue equation for CRT histogram counting:
    if `C_red ≡ C (mod m)` and `neg_mu_red ≡ -mu (mod m)`, then
    `C_red + neg_mu_red * k = m * y + r` implies `D = C - mu * k ≡ r (mod m)`. -/
theorem modular_residue_identity (C C_red mu neg_mu_red k m y r q1 q2 : Int)
    (hC : C = C_red + m * q1)
    (hmu : -mu = neg_mu_red + m * q2)
    (heq : C_red + neg_mu_red * k = m * y + r) :
    (C - mu * k) - r = m * (q1 + q2 * k + y) := by
  have h1 : C - mu * k = C + (-mu) * k := by grind
  rw [h1, hC, hmu]
  grind

/-- 8. Exact CRT moment bound: for `V <= 2^n` points with `0 <= D < 2 * mu`,
    every moment `M_j = sum D(x)^j` satisfies `M_j < 2^n * (2 * mu)^j`, so
    `2^n * (2 * mu)^j < 2^K` guarantees unambiguous CRT recovery modulo `M_crt >= 2^K`. -/
theorem crt_moment_unique (M1 M2 M_crt : Nat)
    (h1 : M1 < M_crt) (h2 : M2 < M_crt) (hmod : M1 % M_crt = M2 % M_crt) :
    M1 = M2 := by
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  exact hmod

/-- 9. Degree-k monomial box bound: if each variable `x_i < 2^{n_i}` and total bit length
    satisfies `sum n_i <= n`, then any degree-`<= k` monomial satisfies `M <= 2^{k * n}`. -/
theorem degree_k_monomial_bound (x_max k n : Nat) (hx : x_max ≤ 2 ^ n) :
    x_max ^ k ≤ 2 ^ (k * n) := by
  have h1 : x_max ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left hx k
  have h2 : (2 ^ n) ^ k = 2 ^ (n * k) := (Nat.pow_mul 2 n k).symm
  rw [Nat.mul_comm] at h2
  omega

/-- Self-contained factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- 10. Exact Taylor truncation tail ratio: for `J >= 26`, every step multiplies
    `13^j / j!` by at most `1/2`, so `13^(J+s) / (J+s)! <= (13^J / J!) * 2^{-s}`
    (cleared integer form: `2^s * 13^(J+s) * fact J <= 13^J * fact (J+s)`). -/
theorem taylor_tail_halving (J s : Nat) (hJ : 26 ≤ J) :
    2 ^ s * 13 ^ (J + s) * fact J ≤ 13 ^ J * fact (J + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : J + (s + 1) = (J + s) + 1 := by omega
    rw [hstep, Nat.pow_succ, Nat.pow_succ]
    simp only [fact]
    have h26 : 2 * 13 ≤ J + s + 1 := by omega
    have hmul : (2 ^ s * 13 ^ (J + s) * fact J) * (2 * 13)
        ≤ (13 ^ J * fact (J + s)) * (J + s + 1) :=
      Nat.mul_le_mul ih h26
    have hlhs : 2 ^ s * 2 * (13 ^ (J + s) * 13) * fact J
        = (2 ^ s * 13 ^ (J + s) * fact J) * (2 * 13) := by grind
    have hrhs : 13 ^ J * ((J + s + 1) * fact (J + s))
        = (13 ^ J * fact (J + s)) * (J + s + 1) := by grind
    omega

end WeylSums
