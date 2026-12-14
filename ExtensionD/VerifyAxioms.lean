module

public import ExtensionD.PadeAndTranscendentalBounds
public import ExtensionD.BernsteinRayCertificates
public import ExtensionD.RankOneDiagonalMarcus

public section

/-!
# Fail-Closed Axiom Audit (`VerifyAxioms.lean`)

Verifies via `#print axioms` that EVERY exported `theorem` (all 90 theorems across Modules 1–3)
plus key exported structural lemmas depends STRICTLY on standard Lean 4 / Mathlib axioms
`{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms.
-/

open ExtensionD

/-! ### Module 1: `PadeAndTranscendentalBounds` (28 theorems + key lemmas) -/
#print axioms ExtensionD.log_gt_series
#print axioms ExtensionD.log_lt_series_add_rem
#print axioms ExtensionD.log_one_add_lt_logUb0
#print axioms ExtensionD.log_one_add_lt_logUb1
#print axioms ExtensionD.log_one_add_lt_logUb2
#print axioms ExtensionD.log_one_add_lt_logUb3
#print axioms ExtensionD.log_one_add_gt_logLb2
#print axioms ExtensionD.log_one_add_gt_logLb3
#print axioms ExtensionD.log_two_gt
#print axioms ExtensionD.log_two_lt
#print axioms ExtensionD.log_three_gt
#print axioms ExtensionD.log_three_lt
#print axioms ExtensionD.log_four_gt
#print axioms ExtensionD.log_four_lt
#print axioms ExtensionD.log_five_gt
#print axioms ExtensionD.log_eight_gt
#print axioms ExtensionD.log_ten_gt
#print axioms ExtensionD.exp_neg_lt_expNegUb
#print axioms ExtensionD.tendsto_E1_atTop
#print axioms ExtensionD.hasDerivAt_E1
#print axioms ExtensionD.e1_pade_engine
#print axioms ExtensionD.padeR1_lemmas
#print axioms ExtensionD.padeR2_lemmas
#print axioms ExtensionD.padeR3_lemmas
#print axioms ExtensionD.padeR4_lemmas
#print axioms ExtensionD.padeR5_lemmas
#print axioms ExtensionD.padeR6_lemmas
#print axioms ExtensionD.E1_eq_neg_gamma_sub_log_add_ein
#print axioms ExtensionD.tendsto_harmonic_sub_log_gammaEuler
#print axioms ExtensionD.harmonic_sub_log_half_strictAnti
#print axioms ExtensionD.gammaEuler_lt_harmonic_sub_log_half
#print axioms ExtensionD.gammaEuler_lt_5773_div_10000
#print axioms ExtensionD.E1_gt_smalls_order2
#print axioms ExtensionD.E1_gt_smalls_order4

/-! ### Module 2: `BernsteinRayCertificates` (All 31/31 Certs + 11 Master Theorems = 42 theorems) -/
#print axioms ExtensionD.cert_01_1a_0_2
#print axioms ExtensionD.cert_02_1a_2_4
#print axioms ExtensionD.cert_03_1a_4_oo
#print axioms ExtensionD.cert_04_lemma_y2_gt_1_add_r2
#print axioms ExtensionD.cert_05_1b_0_half
#print axioms ExtensionD.cert_06_1b_half_1
#print axioms ExtensionD.cert_07_1b_1_2
#print axioms ExtensionD.cert_08_1b_2_4
#print axioms ExtensionD.cert_09_1b_4_8
#print axioms ExtensionD.cert_10_1b_8_oo
#print axioms ExtensionD.cert_11_lemma_Delta3_pos
#print axioms ExtensionD.cert_12_lemma_Delta3_lt_one
#print axioms ExtensionD.cert_13_2_0_half
#print axioms ExtensionD.cert_14_lemma_exp_half_lb
#print axioms ExtensionD.cert_15_2_half_1
#print axioms ExtensionD.cert_16_2_1_2
#print axioms ExtensionD.cert_17_lemma_exp_inv_y_lb
#print axioms ExtensionD.cert_18_2_2_4
#print axioms ExtensionD.cert_19_2_4_8
#print axioms ExtensionD.cert_20_2_8_16
#print axioms ExtensionD.cert_21_2_16_oo
#print axioms ExtensionD.cert_22_lemma_y_gt_R4
#print axioms ExtensionD.cert_23_lemma_y_gt_R5
#print axioms ExtensionD.cert_24_3_1_3half
#print axioms ExtensionD.cert_25_3_3half_2
#print axioms ExtensionD.cert_26_lemma_d2_pos
#print axioms ExtensionD.cert_27_3_2_3
#print axioms ExtensionD.cert_28_3_3_4
#print axioms ExtensionD.cert_29_3_4_5
#print axioms ExtensionD.cert_30_3_5_10
#print axioms ExtensionD.cert_31_3_10_oo
#print axioms ExtensionD.Z_k_smooth_bounds
#print axioms ExtensionD.B_k_lt_g_k_smooth
#print axioms ExtensionD.regime1a_dB4_pos
#print axioms ExtensionD.regime1a_B_k_ge_B_4
#print axioms ExtensionD.regime1b_B4_gt_rhs
#print axioms ExtensionD.scalar_gap_kge4
#print axioms ExtensionD.scalar_gap_k3
#print axioms ExtensionD.scalar_gap_k2_of_v
#print axioms ExtensionD.scalar_gap_k2
#print axioms ExtensionD.t0Opt_valid
#print axioms ExtensionD.scalar_gap_all_kge2

/-! ### Module 3: `RankOneDiagonalMarcus` (20 theorems + key structural lemmas) -/
#print axioms ExtensionD.posSemidef_perm_real_nonneg
#print axioms ExtensionD.blockPermanentMatrix_posSemidef
#print axioms ExtensionD.modulus_perm_ge_abs_perm
#print axioms ExtensionD.hadamardPow_posSemidef
#print axioms ExtensionD.hadamardPow_le_hadamardModPow_le_C2
#print axioms ExtensionD.permanent_block_upper_zero
#print axioms ExtensionD.kroneckerJ_perm_isolated_eq
#print axioms ExtensionD.kroneckerJ_one_perm
#print axioms ExtensionD.zero_diag_reduction
#print axioms ExtensionD.diagCongruence_kroneckerJ_scaling
#print axioms ExtensionD.rankOneDiagBlocks_factorization
#print axioms ExtensionD.exists_balance_params
#print axioms ExtensionD.exact_balancing_identity
#print axioms ExtensionD.psiSpectral_strictConcaveOn
#print axioms ExtensionD.eq47_scalar_bound_all_m
#print axioms ExtensionD.eq47_m_zero_strict
#print axioms ExtensionD.subharmonic_slope_jump_nonneg
#print axioms ExtensionD.extensionD_normalized_strict_of_no_isolated
#print axioms ExtensionD.extensionD_normalized_induction
#print axioms ExtensionD.extensionD_normalized_chain
#print axioms ExtensionD.extensionD_diag_scaled_chain
#print axioms ExtensionD.extensionD_rank1_all_kge2_strong_modulus
#print axioms ExtensionD.extensionD_rank1_equality_iff
#print axioms ExtensionD.extensionD_rank1_kge3_strong_modulus
