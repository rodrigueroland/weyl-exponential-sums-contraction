import WeylSums

open WeylSums

-- ShortRepresentative.lean (10 theorems)
#print axioms quotient_pair_unique
#print axioms coarse_monomial_bound
#print axioms coarse_poly_error_bound
#print axioms short_rep_identity
#print axioms short_rep_window
#print axioms short_rep_strict_lt_two_mu
#print axioms modular_residue_identity
#print axioms crt_moment_unique
#print axioms degree_k_monomial_bound
#print axioms taylor_tail_halving

-- BivariateCarry.lean (9 theorems)
#print axioms bivariate_degY_points
#print axioms bivariate_degZ_blocks
#print axioms centered_rep_unique
#print axioms carry_chain_iff_zero
#print axioms carry_chain_zero_iff
#print axioms carry_step_unique
#print axioms carry_width_stable
#print axioms linear_wire_tradeoff
#print axioms sqrt_degree_balance

-- SingleContraction.lean (7 theorems)
#print axioms phase_product_telescoping
#print axioms phase_product_error_factor
#print axioms gaussian_poly_index_injective
#print axioms gaussian_poly_deg_lt_ell
#print axioms single_contraction_no_overflow
#print axioms single_contraction_centered_safe
#print axioms single_contraction_truncation_cubic_lower

-- BarriersAndPacking.lean (9 theorems)
#print axioms packing_ceiling_r9_coarse
#print axioms packing_ceiling_r9_tight
#print axioms packing_ceiling_openai_d1
#print axioms packing_blocks_L_half
#print axioms two_pass_half_balance
#print axioms geode3_ordered_fixes_top_two
#print axioms geode3_at_most_two_exposed
#print axioms product_geode_visibility_ratio
#print axioms scored_exterior_union_bound

def main : IO Unit :=
  IO.println "WeylSums pure Lean 4.36.0 proof audit completed (35 theorems)."
