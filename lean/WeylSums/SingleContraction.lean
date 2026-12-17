import Std

/-!
  SingleContraction.lean — Single-contraction polynomial ring `(Z / 2^{P_0} Z)[X] / (X^ell)`
  for linear precision `b = O(n)` and arbitrary fixed degree `k >= 3`:
  - phase-splitting telescoping bound `(1 + delta)^g <= 1 + 2 * g * delta`,
  - Gaussian-integer polynomial exponent packing injectivity `(q, d) -> q * S0 + d`,
  - degree bound `< ell` ensuring zero polynomial wrap-around,
  - exact coefficient magnitude bound `2^n * (2 * L * B)^g <= 2^{P0 - 2}` ensuring
    exact centered recovery modulo `2^{P0}`,
  - truncation-length degree floor `ell = (g+1)*(g*(L-1)+1)` explaining why `g = O(n^{1/3})`
    and `Delta_phase = Omega(n^{2/3})` in the single-contraction regime.

  100% self-contained pure Lean 4.36.0 (zero Mathlib, zero sorry, zero custom axioms).
-/

namespace WeylSums

/-- 1. Finite telescoping power bound for `g` approximate unit-modulus Gaussian factors:
    for `0 <= delta` and `2 * g * delta <= 1`, `(1 + delta)^g <= 1 + 2 * g * delta`. -/
theorem phase_product_telescoping (g : Nat) (delta : Rat)
    (hd : 0 ≤ delta) (hsmall : 2 * (g : Rat) * delta ≤ 1) :
    (1 + delta) ^ g ≤ 1 + 2 * (g : Rat) * delta := by
  induction g with
  | zero => simp [Rat.add_zero]
  | succ g ih =>
    have hc : ((g + 1 : Nat) : Rat) = (g : Rat) + 1 := by simp
    rw [hc] at hsmall ⊢
    have hg : 2 * (g : Rat) * delta ≤ 1 := by grind
    have h1 : 0 ≤ 1 + delta := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_right (ih hg) h1
    have h3 := Rat.mul_le_mul_of_nonneg_right hg hd
    rw [Rat.pow_succ]
    grind

/-- 2. Exact upper bound on the product approximation error across `g` groups:
    `g * delta * (1 + delta)^(g - 1) <= 2 * g * delta` whenever `2 * g * delta <= 1`. -/
theorem phase_product_error_factor (g : Nat) (delta : Rat)
    (_hg : 1 ≤ g) (hd : 0 ≤ delta) (hsmall : 2 * (g : Rat) * delta ≤ 1) :
    (g : Rat) * delta * (1 + delta) ^ (g - 1) ≤ 2 * (g : Rat) * delta := by
  have hsub : 2 * ((g - 1 : Nat) : Rat) * delta ≤ 1 := by
    have hcast : ((g - 1 : Nat) : Rat) ≤ (g : Rat) := by
      have : g - 1 ≤ g := Nat.sub_le g 1
      exact Rat.natCast_le_natCast.mpr this
    have hmul := Rat.mul_le_mul_of_nonneg_right hcast hd
    grind
  have hpow := phase_product_telescoping (g - 1) delta hd hsub
  have h2 : (1 + delta) ^ (g - 1) ≤ 2 := by grind
  have hgd : 0 ≤ (g : Rat) * delta := Rat.mul_nonneg (Rat.natCast_nonneg) hd
  have hmul := Rat.mul_le_mul_of_nonneg_left h2 hgd
  grind

/-- 3. Injectivity of the Gaussian-integer polynomial exponent map `(q, d) |-> q * S0 + d`
    for `0 <= d < S0`: every monomial exponent uniquely identifies both the power `i^q`
    and the base-B digit position `d`. -/
theorem gaussian_poly_index_injective (S0 q1 d1 q2 d2 : Nat)
    (hd1 : d1 < S0) (hd2 : d2 < S0)
    (heq : q1 * S0 + d1 = q2 * S0 + d2) :
    q1 = q2 ∧ d1 = d2 := by
  have hS0 : S0 > 0 := by omega
  have hq : q1 = q2 := by
    by_cases hlt : q1 < q2
    · have : (q1 + 1) * S0 ≤ q2 * S0 := Nat.mul_le_mul_right S0 hlt
      have : q1 * S0 + S0 ≤ q2 * S0 := by rw [Nat.add_mul, Nat.one_mul] at this; exact this
      omega
    · by_cases hgt : q2 < q1
      · have : (q2 + 1) * S0 ≤ q1 * S0 := Nat.mul_le_mul_right S0 hgt
        have : q2 * S0 + S0 ≤ q1 * S0 := by rw [Nat.add_mul, Nat.one_mul] at this; exact this
        omega
      · omega
  subst hq
  exact ⟨rfl, by omega⟩

/-- 4. Zero polynomial wrap-around: if `q <= g` and `d <= g * (L - 1)` with `S0 = g * (L - 1) + 1`
    and `ell = (g + 1) * S0`, then `q * S0 + d < ell`. -/
theorem gaussian_poly_deg_lt_ell (g L q d : Nat)
    (hq : q ≤ g) (hd : d ≤ g * (L - 1)) :
    q * (g * (L - 1) + 1) + d < (g + 1) * (g * (L - 1) + 1) := by
  let S0 := g * (L - 1) + 1
  have hd_lt : d < S0 := by omega
  have hqS : q * S0 ≤ g * S0 := Nat.mul_le_mul_right S0 hq
  have hmul : (g + 1) * S0 = g * S0 + S0 := by rw [Nat.add_mul, Nat.one_mul]
  change q * S0 + d < (g + 1) * S0
  omega

/-- 5. Exact coefficient magnitude bound guaranteeing centered recovery modulo `2^{P0}`:
    if `2 * L <= 2^tL` and `B = 2^w`, then `2^n * (2 * L * B)^g <= 2^{n + g * (w + tL)}`,
    so with `P0 = n + g * (w + tL) + 2`, every summed coefficient has `|C_e| <= 2^{P0 - 2} < 2^{P0 - 1}`. -/
theorem single_contraction_no_overflow (n g w tL L : Nat)
    (hL : 2 * L ≤ 2 ^ tL) :
    2 ^ n * (2 * L * 2 ^ w) ^ g ≤ 2 ^ (n + g * (w + tL)) := by
  have hbase : 2 * L * 2 ^ w ≤ 2 ^ (w + tL) := by
    have h1 : 2 * L * 2 ^ w ≤ 2 ^ tL * 2 ^ w := Nat.mul_le_mul_right (2 ^ w) hL
    have h2 : 2 ^ tL * 2 ^ w = 2 ^ (tL + w) := (Nat.pow_add 2 tL w).symm
    rw [Nat.add_comm tL w] at h2
    omega
  have hpow : (2 * L * 2 ^ w) ^ g ≤ (2 ^ (w + tL)) ^ g := Nat.pow_le_pow_left hbase g
  have hpow2 : (2 ^ (w + tL)) ^ g = 2 ^ ((w + tL) * g) := (Nat.pow_mul 2 (w + tL) g).symm
  have hmul : 2 ^ n * (2 * L * 2 ^ w) ^ g ≤ 2 ^ n * 2 ^ (g * (w + tL)) := by
    rw [Nat.mul_comm (w + tL) g] at hpow2
    rw [← hpow2]
    exact Nat.mul_le_mul_left (2 ^ n) hpow
  have hcomb : 2 ^ n * 2 ^ (g * (w + tL)) = 2 ^ (n + g * (w + tL)) :=
    (Nat.pow_add 2 n (g * (w + tL))).symm
  omega

/-- 6. Centered lifting safety: if `|c| <= 2^{P0 - 2}` and `P0 >= 2`, then `2 * |c| < 2^{P0}`,
    so the centered representative modulo `2^{P0}` is strictly unique. -/
theorem single_contraction_centered_safe (P0 : Nat) (hP : 2 ≤ P0) :
    2 * 2 ^ (P0 - 2) < 2 ^ P0 := by
  have h1 : P0 = (P0 - 2) + 2 := by omega
  conv => rhs; rw [h1, Nat.pow_add]
  have hpos : 0 < 2 ^ (P0 - 2) := Nat.pow_pos (by omega)
  omega

/-- 7. Structural degree floor of the single-contraction ring:
    if `L - 1 >= g` (as occurs when `F >= n` and `w_dig = ceil(n / g)` so `L >= g`),
    then `ell = (g + 1) * (g * (L - 1) + 1) >= g^3`. Thus requiring `ell <= C * n` forces
    `g^3 <= C * n`, hence phase-vertex degree `h / g = Omega(n^{2/3})`. -/
theorem single_contraction_truncation_cubic_lower (g L : Nat) (hL : g ≤ L - 1) :
    g * g * g ≤ (g + 1) * (g * (L - 1) + 1) := by
  have h1 : g * g ≤ g * (L - 1) := Nat.mul_le_mul_left g hL
  have h2 : g * g ≤ g * (L - 1) + 1 := by omega
  have h3 : g * (g * g) ≤ (g + 1) * (g * (L - 1) + 1) :=
    Nat.mul_le_mul (Nat.le_succ g) h2
  have h4 : g * g * g = g * (g * g) := by rw [Nat.mul_assoc]
  omega

end WeylSums
