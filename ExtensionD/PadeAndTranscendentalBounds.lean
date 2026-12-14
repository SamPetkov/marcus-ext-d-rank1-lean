module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
# Module 1: Stieltjes–Laguerre Padé Bounds for `E₁(s)` and Pure-`ℚ` Transcendental Brackets

Complete, unconditional, zero-`sorry`, zero-`native_decide`, standard-axioms-only Lean 4.36
formalization of all elementary and special-function bounds used in Extension D:

1. **Exact Rational Log Bounds (`logUb0..3`, `logLb2..3`):** proved via `w = u / (2 + u)`
   and calculus, certifying pure-`ℚ` brackets for `log 2, log 3, log 4, log 5, log 8, log 10`.
2. **Elementary Exponential & `-log(1 - z)` Taylor Bounds:** `e^{-s} < (∑_{j=0}^d s^j / j!)⁻¹`,
   alternating even/odd Taylor bounds for `e^{-s}`, and `-log(1 - z) > ∑_{j=1}^m z^j / j`.
3. **Exponential Integral `E₁(s) = ∫_{Ioi s} e^{-t} / t dt` & All `6/6` Stieltjes–Laguerre
   Padé Lemmas (`padeR1..padeR6`):** including explicit proofs of
   `Tendsto (fun s => E1 s - exp (-s) * padeRm s) atTop (𝓝 0)` and
   `exp (-s) * padeRm s < E1 s` for all `s > 0` (`m = 1, ..., 6`).
4. **Euler–Mascheroni Constant `γ` & Global Small-`s` `E₁(s)` Lower Bounds:** proved purely
   over `ℚ` via `γ = lim (H_n - log n) < H_32 - log(65/2) < 5773/10000`, giving
   `E1 s > -5773/10000 - log s - ∑_{j=1}^{2m} (-s)^j / (j * j!)` for all `s > 0` (`2m ∈ {2, 4}`).
-/

open scoped BigOperators Topology
open Real Set Filter MeasureTheory

namespace ExtensionD

/-! ### Section 1: Rational Log Series Bounds & Pure-`ℚ` Constant Brackets -/

/-- Partial sum `2 ∑_{j=0}^N w^{2j+1} / (2j+1)` of `log((1 + w) / (1 - w))`. -/
noncomputable def logSeriesPartial (N : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (2 : ℝ) * w ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

lemma hasDerivAt_logSeriesPartial (N : ℕ) (t : ℝ) :
    HasDerivAt (logSeriesPartial N) (∑ j ∈ Finset.range (N + 1), (2 : ℝ) * t ^ (2 * j)) t := by
  unfold logSeriesPartial
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j)) t := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * j + 1) t
  convert (hpow.const_mul (2 : ℝ)).div_const ((2 * j + 1 : ℕ) : ℝ) using 1
  field_simp [hne]

lemma sum_even_pow_eq (N : ℕ) {t : ℝ} (ht : t ^ 2 ≠ 1) :
    (∑ j ∈ Finset.range (N + 1), (2 : ℝ) * t ^ (2 * j)) =
      2 * (1 - t ^ (2 * N + 2)) / (1 - t ^ 2) := by
  rw [← Finset.mul_sum]
  have hpow : ∀ j, t ^ (2 * j) = (t ^ 2) ^ j := fun j => by rw [pow_mul]
  simp_rw [hpow]
  rw [geom_sum_eq ht]
  have hne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  have hne' : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hpow2 : (t ^ 2) ^ (N + 1) = t ^ (2 * N + 2) := by rw [← pow_mul]; ring_nf
  rw [hpow2]
  field_simp [hne, hne']
  ring

lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - t ^ 2)) t := by
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hdiv : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - t) ^ 2) t := by
    have hnum : HasDerivAt (fun y => 1 + y) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hden : HasDerivAt (fun y => 1 - y) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    convert hnum.div hden hm.ne' using 1
    ring
  have harg : (1 + t) / (1 - t) ≠ 0 := (div_pos hp hm).ne'
  convert hdiv.log harg using 1
  field_simp [hp.ne', hm.ne', show 1 - t ^ 2 ≠ 0 by nlinarith]
  ring

/-- Lower bound: for all `z > 1` and `N : ℕ`, `logSeriesPartial N ((z - 1) / (z + 1)) < log z`. -/
theorem log_gt_series {z : ℝ} (hz : 1 < z) (N : ℕ) :
    logSeriesPartial N ((z - 1) / (z + 1)) < Real.log z := by
  set w : ℝ := (z - 1) / (z + 1)
  have hw0 : 0 < w := div_pos (by linarith) (by linarith)
  have hw1 : w < 1 := by dsimp [w]; rw [div_lt_one (by linarith)]; linarith
  have hzw : (1 + w) / (1 - w) = z := by
    dsimp [w]
    have h1 : (z + 1 : ℝ) ≠ 0 := by linarith
    field_simp [h1]; ring
  let F : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - logSeriesPartial N t
  have hF0 : F 0 = 0 := by simp [F, logSeriesPartial]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) w, HasDerivAt F (2 * t ^ (2 * N + 2) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by linarith [ht.2]
    have ht_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht2]
    convert (hasDerivAt_log_one_add_div_one_sub ht1 ht2).sub (hasDerivAt_logSeriesPartial N t) using 1
    rw [sum_even_pow_eq N ht_sq]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht2]
    field_simp [hne]; ring
  have hmono : StrictMonoOn F (Icc 0 w) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 w)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Icc 0 w := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hderiv t ht_mem).deriv]
      have ht0 : 0 < t := ht.1
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hw1]
      positivity
  have hpos : 0 < F w := by
    rw [← hF0]
    exact hmono (left_mem_Icc.mpr (le_of_lt hw0)) (right_mem_Icc.mpr (le_of_lt hw0)) hw0
  dsimp only [F] at hpos
  rw [hzw] at hpos
  linarith

/-- Upper bound: for all `z > 1` and `N : ℕ`,
    `log z < logSeriesPartial N w + 2 w^{2N+3} / ((2N+3) (1 - w^2))` where `w = (z - 1) / (z + 1)`. -/
theorem log_lt_series_add_rem {z : ℝ} (hz : 1 < z) (N : ℕ) :
    Real.log z <
      logSeriesPartial N ((z - 1) / (z + 1)) +
        2 * ((z - 1) / (z + 1)) ^ (2 * N + 3) /
          (((2 * N + 3 : ℕ) : ℝ) * (1 - ((z - 1) / (z + 1)) ^ 2)) := by
  set w : ℝ := (z - 1) / (z + 1)
  have hw0 : 0 < w := div_pos (by linarith) (by linarith)
  have hw1 : w < 1 := by dsimp [w]; rw [div_lt_one (by linarith)]; linarith
  have hzw : (1 + w) / (1 - w) = z := by
    dsimp [w]
    have h1 : (z + 1 : ℝ) ≠ 0 := by linarith
    field_simp [h1]; ring
  have hdenw : 0 < 1 - w ^ 2 := by nlinarith
  let G : ℝ → ℝ := fun t =>
    2 * t ^ (2 * N + 3) / (((2 * N + 3 : ℕ) : ℝ) * (1 - w ^ 2)) -
      (Real.log ((1 + t) / (1 - t)) - logSeriesPartial N t)
  have hG0 : G 0 = 0 := by simp [G, logSeriesPartial]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) w,
      HasDerivAt G (2 * t ^ (2 * N + 2) / (1 - w ^ 2) - 2 * t ^ (2 * N + 2) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by linarith [ht.2]
    have ht_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht2]
    have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * N + 3))
        (((2 * N + 3 : ℕ) : ℝ) * t ^ (2 * N + 2)) t := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * N + 3) t
    have hterm1 : HasDerivAt
        (fun y : ℝ => 2 * y ^ (2 * N + 3) / (((2 * N + 3 : ℕ) : ℝ) * (1 - w ^ 2)))
        (2 * t ^ (2 * N + 2) / (1 - w ^ 2)) t := by
      convert (hpow.const_mul (2 : ℝ)).div_const (((2 * N + 3 : ℕ) : ℝ) * (1 - w ^ 2)) using 1
      have hne : ((2 * N + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne, hdenw.ne']
    have hterm2 : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)) - logSeriesPartial N y)
        (2 * t ^ (2 * N + 2) / (1 - t ^ 2)) t := by
      convert (hasDerivAt_log_one_add_div_one_sub ht1 ht2).sub (hasDerivAt_logSeriesPartial N t) using 1
      rw [sum_even_pow_eq N ht_sq]
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht2]
      field_simp [hne]; ring
    exact hterm1.sub hterm2
  have hmono : StrictMonoOn G (Icc 0 w) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 w)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Icc 0 w := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hderiv t ht_mem).deriv, sub_pos]
      have hdent : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hw1]
      have hlt_den : 1 - w ^ 2 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hnum_pos : 0 < 2 * t ^ (2 * N + 2) := by
        have ht0 : 0 < t := ht.1; positivity
      exact div_lt_div_of_pos_left hnum_pos hdenw hlt_den
  have hpos : 0 < G w := by
    rw [← hG0]
    exact hmono (left_mem_Icc.mpr (le_of_lt hw0)) (right_mem_Icc.mpr (le_of_lt hw0)) hw0
  dsimp only [G] at hpos
  rw [hzw] at hpos
  linarith

/-- Rational `log(1 + u)` bounds matching `anc/verify_extension_d.py` verbatim. -/
noncomputable def logUb0 (u : ℝ) : ℝ := u
noncomputable def logUb1 (u : ℝ) : ℝ := u * (2 + u) / (2 * (1 + u))
noncomputable def logUb2 (u : ℝ) : ℝ :=
  let w := u / (2 + u)
  2 * (w + w ^ 3 / 3 + w ^ 5 / (5 * (1 - w ^ 2)))
noncomputable def logUb3 (u : ℝ) : ℝ :=
  let w := u / (2 + u)
  2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / (7 * (1 - w ^ 2)))
noncomputable def logLb2 (u : ℝ) : ℝ :=
  let w := u / (2 + u)
  2 * (w + w ^ 3 / 3)
noncomputable def logLb3 (u : ℝ) : ℝ :=
  let w := u / (2 + u)
  2 * (w + w ^ 3 / 3 + w ^ 5 / 5)

lemma log_one_add_lt_logUb0 {u : ℝ} (hu : 0 < u) : Real.log (1 + u) < logUb0 u := by
  unfold logUb0
  have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + u) (by linarith : 1 + u ≠ 1)
  linarith

lemma log_one_add_lt_logUb1 {u : ℝ} (hu : 0 < u) : Real.log (1 + u) < logUb1 u := by
  unfold logUb1
  let F : ℝ → ℝ := fun t => t * (2 + t) / (2 * (1 + t)) - Real.log (1 + t)
  have hF0 : F 0 = 0 := by simp [F]
  have hd : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt F (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hq : HasDerivAt (fun y : ℝ => y * (2 + y) / (2 * (1 + y)))
        (((1 * (2 + t) + t * 1) * (2 * (1 + t)) - (t * (2 + t)) * 2) / (2 * (1 + t)) ^ 2) t := by
      have hn : HasDerivAt (fun y : ℝ => y * (2 + y)) (1 * (2 + t) + t * 1) t :=
        (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)
      have hdn : HasDerivAt (fun y : ℝ => 2 * (1 + y)) 2 t := by
        simpa using ((hasDerivAt_id t).const_add 1).const_mul (2 : ℝ)
      exact hn.div hdn (by linarith [ht.1])
    have hl : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1
    convert hq.sub hl using 1
    field_simp [h1]; ring
  have hmono : StrictMonoOn F (Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 u)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
      have ht0 : 0 < t := ht.1
      have h1 : 0 < 1 + t := by linarith
      positivity
  have hpos : 0 < F u := by
    rw [← hF0]
    exact hmono (left_mem_Icc.mpr (le_of_lt hu)) (right_mem_Icc.mpr (le_of_lt hu)) hu
  dsimp only [F] at hpos; linarith

lemma log_one_add_lt_logUb2 {u : ℝ} (hu : 0 < u) : Real.log (1 + u) < logUb2 u := by
  have h := log_lt_series_add_rem (z := 1 + u) (by linarith) 1
  have hw : (1 + u - 1) / (1 + u + 1) = u / (2 + u) := by ring_nf
  rw [hw] at h
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  unfold logUb2
  norm_num at h
  have hEq :
      2 * (u / (2 + u)) + 2 * (u / (2 + u)) ^ 3 / 3 +
        2 * (u / (2 + u)) ^ 5 / (5 * (1 - (u / (2 + u)) ^ 2)) =
      2 * (u / (2 + u) + (u / (2 + u)) ^ 3 / 3 +
        (u / (2 + u)) ^ 5 / (5 * (1 - (u / (2 + u)) ^ 2))) := by ring
  linarith

lemma log_one_add_lt_logUb3 {u : ℝ} (hu : 0 < u) : Real.log (1 + u) < logUb3 u := by
  have h := log_lt_series_add_rem (z := 1 + u) (by linarith) 2
  have hw : (1 + u - 1) / (1 + u + 1) = u / (2 + u) := by ring_nf
  rw [hw] at h
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  unfold logUb3
  norm_num at h
  have hEq :
      2 * (u / (2 + u)) + 2 * (u / (2 + u)) ^ 3 / 3 + 2 * (u / (2 + u)) ^ 5 / 5 +
        2 * (u / (2 + u)) ^ 7 / (7 * (1 - (u / (2 + u)) ^ 2)) =
      2 * (u / (2 + u) + (u / (2 + u)) ^ 3 / 3 + (u / (2 + u)) ^ 5 / 5 +
        (u / (2 + u)) ^ 7 / (7 * (1 - (u / (2 + u)) ^ 2))) := by ring
  linarith

lemma log_one_add_gt_logLb2 {u : ℝ} (hu : 0 < u) : logLb2 u < Real.log (1 + u) := by
  have h := log_gt_series (z := 1 + u) (by linarith) 1
  have hw : (1 + u - 1) / (1 + u + 1) = u / (2 + u) := by ring_nf
  rw [hw] at h
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  unfold logLb2
  norm_num at h ⊢
  linarith

lemma log_one_add_gt_logLb3 {u : ℝ} (hu : 0 < u) : logLb3 u < Real.log (1 + u) := by
  have h := log_gt_series (z := 1 + u) (by linarith) 2
  have hw : (1 + u - 1) / (1 + u + 1) = u / (2 + u) := by ring_nf
  rw [hw] at h
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  unfold logLb3
  norm_num at h ⊢
  linarith

lemma log_one_add_ge_logLb2 {u : ℝ} (hu : 0 ≤ u) : logLb2 u ≤ Real.log (1 + u) := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp [logLb2]
  · exact le_of_lt (log_one_add_gt_logLb2 hpos)

lemma log_one_add_ge_logLb3 {u : ℝ} (hu : 0 ≤ u) : logLb3 u ≤ Real.log (1 + u) := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp [logLb3]
  · exact le_of_lt (log_one_add_gt_logLb3 hpos)

/-- Tighter pure-`ℚ` lower bound on `log 2` used to derive `log 3`, `log 5`, `log 8`, `log 10`, and `γ`. -/
lemma log_two_gt_sharp : (69314 / 100000 : ℝ) < Real.log 2 := by
  have h1 := log_one_add_gt_logLb3 (u := (1 / 3 : ℝ)) (by norm_num)
  have h2 := log_one_add_gt_logLb3 (u := (1 / 2 : ℝ)) (by norm_num)
  have hmul : Real.log (2 : ℝ) = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hmul]; unfold logLb3 at h1 h2; norm_num at h1 h2; linarith

/-- Pure-`ℚ` rational brackets for `log 2, log 3, log 4, log 5, log 8, log 10`. -/
theorem log_two_gt : (6931 / 10000 : ℝ) < Real.log 2 := by
  linarith [log_two_gt_sharp]

theorem log_two_lt : Real.log 2 < (6932 / 10000 : ℝ) := by
  have h1 := log_one_add_lt_logUb3 (u := (1 / 3 : ℝ)) (by norm_num)
  have h2 := log_one_add_lt_logUb3 (u := (1 / 2 : ℝ)) (by norm_num)
  have hmul : Real.log (2 : ℝ) = Real.log (1 + 1 / 3) + Real.log (1 + 1 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hmul]; unfold logUb3 at h1 h2; norm_num at h1 h2; linarith

theorem log_three_gt : (10986 / 10000 : ℝ) < Real.log 3 := by
  have h1 := log_one_add_gt_logLb3 (u := (1 / 2 : ℝ)) (by norm_num)
  have h2 := log_two_gt_sharp
  have hmul : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hmul]; unfold logLb3 at h1; norm_num at h1; linarith

theorem log_three_lt : Real.log 3 < (10987 / 10000 : ℝ) := by
  have h1 := log_one_add_lt_logUb3 (u := (1 / 2 : ℝ)) (by norm_num)
  have h2 := log_two_lt
  have hmul : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hmul]; unfold logUb3 at h1; norm_num at h1; linarith

theorem log_four_gt : (13862 / 10000 : ℝ) < Real.log 4 := by
  have h : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; ring
  linarith [log_two_gt_sharp]

theorem log_four_lt : Real.log 4 < (13863 / 10000 : ℝ) := by
  have h1 := log_one_add_lt_logUb3 (u := (1 / 3 : ℝ)) (by norm_num)
  have h2 := log_one_add_lt_logUb3 (u := (1 / 2 : ℝ)) (by norm_num)
  have hmul : Real.log (2 : ℝ) = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; ring
  unfold logUb3 at h1 h2; norm_num at h1 h2; linarith

theorem log_five_gt : (16094 / 10000 : ℝ) < Real.log 5 := by
  have h1 := log_one_add_gt_logLb3 (u := (1 / 4 : ℝ)) (by norm_num)
  have h2 := log_two_gt_sharp
  have hmul : Real.log (5 : ℝ) = 2 * Real.log 2 + Real.log (5 / 4) := by
    have h4 : (5 : ℝ) = (2 : ℝ) ^ 2 * (5 / 4) := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [hmul]; unfold logLb3 at h1; norm_num at h1; linarith

theorem log_eight_gt : (20794 / 10000 : ℝ) < Real.log 8 := by
  have h : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [this, Real.log_pow]; ring
  have h1 := log_one_add_gt_logLb3 (u := (1 / 3 : ℝ)) (by norm_num)
  have h2 := log_one_add_gt_logLb3 (u := (1 / 2 : ℝ)) (by norm_num)
  have hmul : Real.log (2 : ℝ) = Real.log (1 + 1 / 3) + Real.log (1 + 1 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  unfold logLb3 at h1 h2; norm_num at h1 h2
  linarith

theorem log_ten_gt : (23025 / 10000 : ℝ) < Real.log 10 := by
  have h2 := log_two_gt
  have h5 := log_five_gt
  have hmul : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hmul]; linarith

/-! ### Section 2: Elementary Exponential & `-log(1 - z)` Taylor Bounds -/

/-- Reciprocal Taylor upper bound `expNegUb deg s = (∑_{j=0}^deg s^j / j!)⁻¹` for `e^{-s}`. -/
noncomputable def expNegUb (deg : ℕ) (s : ℝ) : ℝ :=
  1 / ∑ j ∈ Finset.range (deg + 1), s ^ j / (j.factorial : ℝ)

theorem exp_neg_lt_expNegUb {s : ℝ} (hs : 0 < s) (deg : ℕ) :
    Real.exp (-s) < expNegUb deg s := by
  unfold expNegUb
  have hsum_pos : 0 < ∑ j ∈ Finset.range (deg + 1), s ^ j / (j.factorial : ℝ) := by
    refine Finset.sum_pos (fun j _ => by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hle := Real.sum_le_exp_of_nonneg (le_of_lt hs) (deg + 2)
  rw [Finset.sum_range_succ] at hle
  have hrem_pos : 0 < s ^ (deg + 1) / ((deg + 1).factorial : ℝ) := by positivity
  have hlt : ∑ j ∈ Finset.range (deg + 1), s ^ j / (j.factorial : ℝ) < Real.exp s := by linarith
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ hsum_pos hlt

lemma exp_neg_gt_one_sub {s : ℝ} (hs : 0 < s) : 1 - s < Real.exp (-s) := by
  have h := Real.add_one_lt_exp (show -s ≠ 0 by linarith)
  linarith

lemma exp_neg_lt_even2 {s : ℝ} (hs : 0 < s) : Real.exp (-s) < 1 - s + s ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf0 : f 0 = 0 := by simp [f]
  have hd : ∀ t, HasDerivAt f (Real.exp (-t) - (1 - t)) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + t) t := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
      convert ((hasDerivAt_id t).const_sub 1).add hsq using 1
      ext y; simp [Pi.add_apply]
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_neg t).exp using 1; ring
    convert h1.sub h2 using 1; ring
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hd t).deriv]; linarith [exp_neg_gt_one_sub (mem_Ioi.mp ht)]
  have hpos : 0 < f s := by rw [← hf0]; exact hm self_mem_Ici (le_of_lt hs) hs
  dsimp only [f] at hpos; linarith

lemma exp_neg_gt_odd3 {s : ℝ} (hs : 0 < s) : 1 - s + s ^ 2 / 2 - s ^ 3 / 6 < Real.exp (-s) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hf0 : f 0 = 0 := by simp [f]
  have hd : ∀ t, HasDerivAt f (1 - t + t ^ 2 / 2 - Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_neg t).exp using 1; ring
    have h2 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - y ^ 3 / 6) (-1 + t - t ^ 2 / 2) t := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
      have hcu : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1; ring
      convert (((hasDerivAt_id t).const_sub 1).add hsq).sub hcu using 1
      ext y; simp [Pi.add_apply, Pi.sub_apply]
    convert h1.sub h2 using 1; ring
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hd t).deriv]; linarith [exp_neg_lt_even2 (mem_Ioi.mp ht)]
  have hpos : 0 < f s := by rw [← hf0]; exact hm self_mem_Ici (le_of_lt hs) hs
  dsimp only [f] at hpos; linarith

lemma exp_neg_lt_even4 {s : ℝ} (hs : 0 < s) :
    Real.exp (-s) < 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - Real.exp (-t)
  have hf0 : f 0 = 0 := by simp [f]
  have hd : ∀ t, HasDerivAt f (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24)
        (-1 + t - t ^ 2 / 2 + t ^ 3 / 6) t := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
      have hcu : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1; ring
      have hqu : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (t ^ 3 / 6) t := by
        convert (hasDerivAt_pow 4 t).div_const (24 : ℝ) using 1; ring
      convert ((((hasDerivAt_id t).const_sub 1).add hsq).sub hcu).add hqu using 1
      ext y; simp [Pi.add_apply, Pi.sub_apply]
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_neg t).exp using 1; ring
    convert h1.sub h2 using 1; ring
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hd t).deriv]; linarith [exp_neg_gt_odd3 (mem_Ioi.mp ht)]
  have hpos : 0 < f s := by rw [← hf0]; exact hm self_mem_Ici (le_of_lt hs) hs
  dsimp only [f] at hpos; linarith

lemma neg_log_one_sub_gt_series {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, z ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) < -Real.log (1 - z) := by
  let F : ℝ → ℝ := fun t => -Real.log (1 - t) - ∑ j ∈ Finset.range m, t ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  have hF0 : F 0 = 0 := by simp [F]
  have hd : ∀ t ∈ Icc (0 : ℝ) z, HasDerivAt F (t ^ m / (1 - t)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hlog : HasDerivAt (fun y => -Real.log (1 - y)) (1 / (1 - t)) t := by
      have h1 : HasDerivAt (fun y => Real.log (1 - y)) ((-1) / (1 - t)) t :=
        ((hasDerivAt_id t).const_sub 1).log h1t.ne'
      convert h1.neg using 1; ring
    have hsum : HasDerivAt (fun y => ∑ j ∈ Finset.range m, y ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        (∑ j ∈ Finset.range m, t ^ j) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp : HasDerivAt (fun y : ℝ => y ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * t ^ j) t := by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (j + 1) t
      convert hp.div_const ((j + 1 : ℕ) : ℝ) using 1
      field_simp [hne]
    convert hlog.sub hsum using 1
    have ht1 : t ≠ 1 := by linarith [ht.2]
    rw [geom_sum_eq ht1]
    have h1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    field_simp [h1t.ne', h1]; ring
  have hm : StrictMonoOn F (Icc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 z)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
      have ht0 : 0 < t := ht.1
      have h1t : 0 < 1 - t := by linarith [ht.2]
      positivity
  have hpos : 0 < F z := by
    rw [← hF0]
    exact hm (left_mem_Icc.mpr (le_of_lt hz0)) (right_mem_Icc.mpr (le_of_lt hz0)) hz0
  dsimp only [F] at hpos; linarith

lemma neg_log_one_sub_gt_1 {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : z < -Real.log (1 - z) := by
  have h := neg_log_one_sub_gt_series hz0 hz1 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h; linarith

lemma neg_log_one_sub_gt_2 {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    z + z ^ 2 / 2 < -Real.log (1 - z) := by
  have h := neg_log_one_sub_gt_series hz0 hz1 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h; linarith

lemma neg_log_one_sub_gt_3 {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    z + z ^ 2 / 2 + z ^ 3 / 3 < -Real.log (1 - z) := by
  have h := neg_log_one_sub_gt_series hz0 hz1 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h; linarith

/-! ### Section 3: Exponential Integral `E₁(s)` and All `6/6` Stieltjes–Laguerre Padé Lemmas -/

/-- The exponential integral `E₁(s) = ∫_{Ioi s} e^{-t} / t dt` for `s > 0`. -/
noncomputable def E1 (s : ℝ) : ℝ :=
  ∫ t in Ioi s, Real.exp (-t) / t

lemma integrableOn_e1Integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi s) := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) / s) (Ioi s) :=
    (integrableOn_exp_neg_Ioi s).div_const s
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Ioi s) := by
      refine ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id ?_
      intro t ht; exact (lt_trans hs (mem_Ioi.mp ht)).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hs (mem_Ioi.mp ht)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hs (le_of_lt (mem_Ioi.mp ht))

lemma E1_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ E1 s := by
  unfold E1
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht_pos : 0 < t := lt_trans hs (mem_Ioi.mp ht)
  positivity

lemma E1_le_exp_div {s : ℝ} (hs : 0 < s) : E1 s ≤ Real.exp (-s) / s := by
  unfold E1
  have hle : ∫ t in Ioi s, Real.exp (-t) / t ≤ ∫ t in Ioi s, Real.exp (-t) / s := by
    refine setIntegral_mono_on (integrableOn_e1Integrand hs)
      ((integrableOn_exp_neg_Ioi s).div_const s) measurableSet_Ioi fun t ht => ?_
    exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hs (le_of_lt (mem_Ioi.mp ht))
  have hrhs : ∫ t in Ioi s, Real.exp (-t) / s = Real.exp (-s) / s := by
    rw [integral_div, integral_exp_neg_Ioi s]
  linarith

/-- Explicit limit `lim_{s → ∞} E₁(s) = 0`. -/
theorem tendsto_E1_atTop : Tendsto E1 atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun s : ℝ => Real.exp (-s) / s) atTop (𝓝 0) from ?_) ?_ ?_
  · have h1 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using h1.mul h2
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using E1_nonneg hs
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using E1_le_exp_div hs

lemma E1_sub_E1_eq_intervalIntegral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    E1 a - E1 b = ∫ t in a..b, Real.exp (-t) / t := by
  unfold E1
  have hunion : Ioi a = Ioc a b ∪ Ioi b := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      by_cases htb : t ≤ b
      · exact Or.inl ⟨ht, htb⟩
      · exact Or.inr (lt_of_not_ge htb)
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact lt_of_le_of_lt hab h2
  have hdisj : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2
  have hint_a := integrableOn_e1Integrand ha
  have hint_ioc : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioc a b) :=
    hint_a.mono_set (fun t ht => ht.1)
  have hint_ioi : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi b) :=
    integrableOn_e1Integrand (lt_of_lt_of_le ha hab)
  have hadd : ∫ t in Ioi a, Real.exp (-t) / t =
      (∫ t in Ioc a b, Real.exp (-t) / t) + ∫ t in Ioi b, Real.exp (-t) / t := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi]
  rw [intervalIntegral.integral_of_le hab]
  linarith

/-- Derivative of `E₁`: `(d/ds) E₁(s) = -e^{-s} / s` for all `s > 0`. -/
theorem hasDerivAt_E1 {s : ℝ} (hs : 0 < s) :
    HasDerivAt E1 (-Real.exp (-s) / s) s := by
  let a : ℝ := s / 2
  have ha : 0 < a := by positivity
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Ioi 0) :=
    ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
      (fun t ht => (mem_Ioi.mp ht).ne')
  have hev : E1 =ᶠ[𝓝 s] fun x => E1 a - ∫ t in a..x, Real.exp (-t) / t := by
    filter_upwards [lt_mem_nhds (show a < s by dsimp [a]; linarith)] with x hx
    have h := E1_sub_E1_eq_intervalIntegral ha (le_of_lt hx)
    linarith
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => Real.exp (-t) / t) (𝓝 s) volume :=
    (by fun_prop : Measurable (fun t : ℝ => Real.exp (-t) / t)).stronglyMeasurable.stronglyMeasurableAtFilter
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-t) / t) volume a s := by
    apply ContinuousOn.intervalIntegrable
    refine hcont.mono fun t ht => ?_
    rw [uIcc_of_le (show a ≤ s by dsimp [a]; linarith)] at ht
    exact lt_of_lt_of_le ha ht.1
  have hftc := intervalIntegral.integral_hasDerivAt_right hint hmeas (hcont.continuousAt (Ioi_mem_nhds hs))
  have hsub := (hasDerivAt_const s (E1 a)).sub hftc
  have hres := hsub.congr_of_eventuallyEq hev
  convert hres using 1
  ring

/-- General Padé lower-bound engine: if `R` is differentiable on `(0, ∞)`, `1/s + R'(s) - R(s) > 0`,
    and `e^{-s} R(s) → 0` as `s → ∞`, then `D(s) = E₁(s) - e^{-s} R(s)` tends to `0` at `∞`
    and satisfies `E₁(s) > e^{-s} R(s)` for all `s > 0`. -/
theorem e1_pade_engine {R R' : ℝ → ℝ}
    (hR_deriv : ∀ s, 0 < s → HasDerivAt R (R' s) s)
    (hR_pos : ∀ s, 0 < s → 0 < 1 / s + R' s - R s)
    (hR_lim : Tendsto (fun s => Real.exp (-s) * R s) atTop (𝓝 0)) :
    Tendsto (fun s => E1 s - Real.exp (-s) * R s) atTop (𝓝 0) ∧
    ∀ s, 0 < s → Real.exp (-s) * R s < E1 s := by
  let D : ℝ → ℝ := fun s => E1 s - Real.exp (-s) * R s
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    simpa [D] using tendsto_E1_atTop.sub hR_lim
  refine ⟨hD_lim, fun s hs => ?_⟩
  have hD_deriv : ∀ t, 0 < t → HasDerivAt D (-(Real.exp (-t) * (1 / t + R' t - R t))) t := by
    intro t ht
    have h1 := hasDerivAt_E1 ht
    have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_neg t).exp using 1; ring
    have h2 := he.mul (hR_deriv t ht)
    convert h1.sub h2 using 1; ring
  have hanti : StrictAntiOn D (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun t ht => (hD_deriv t (mem_Ioi.mp ht)).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioi] at ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [(hD_deriv t ht0).deriv]
      have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
      have hpos := hR_pos t ht0
      nlinarith
  have hD_pos : 0 < D s := by
    by_contra hle; push Not at hle
    have hs1 : s < s + 1 := by linarith
    have hs1_pos : (0 : ℝ) < s + 1 := by linarith
    have hlt : D (s + 1) < D s := hanti hs hs1_pos hs1
    have hneg : D (s + 1) < 0 := lt_of_lt_of_le hlt hle
    have hev_le : ∀ᶠ u in atTop, D u ≤ D (s + 1) := by
      filter_upwards [eventually_ge_atTop (s + 1)] with u hu
      rcases hu.eq_or_lt with rfl | hgt
      · exact le_rfl
      · exact le_of_lt (hanti hs1_pos (lt_trans hs1_pos hgt) hgt)
    have hlim_le : (0 : ℝ) ≤ D (s + 1) := le_of_tendsto hD_lim hev_le
    linarith
  dsimp only [D] at hD_pos; linarith

/-- Helper: `e^{-s} * (P(s) / Q(s)) → 0` as `s → ∞` whenever `0 ≤ P(s) / Q(s) ≤ C` for `s ≥ 1`. -/
lemma tendsto_exp_neg_mul_of_bdd {R : ℝ → ℝ} {C : ℝ}
    (h0 : ∀ s, 1 ≤ s → 0 ≤ R s) (hC : ∀ s, 1 ≤ s → R s ≤ C) :
    Tendsto (fun s => Real.exp (-s) * R s) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hexp0.mul_const C) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (h0 s hs)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact mul_le_mul_of_nonneg_left (hC s hs) (le_of_lt (Real.exp_pos _))

/-! #### Explicit Stieltjes–Laguerre Padé Convergents `R₁..R₆` -/

noncomputable def padeR1 (s : ℝ) : ℝ := 1 / (s + 1)
noncomputable def padeR2 (s : ℝ) : ℝ := (s + 3) / (s ^ 2 + 4 * s + 2)
noncomputable def padeR3 (s : ℝ) : ℝ := (s ^ 2 + 8 * s + 11) / (s ^ 3 + 9 * s ^ 2 + 18 * s + 6)
noncomputable def padeR4 (s : ℝ) : ℝ :=
  (s ^ 3 + 15 * s ^ 2 + 58 * s + 50) / (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24)
noncomputable def padeR5 (s : ℝ) : ℝ :=
  (s ^ 4 + 24 * s ^ 3 + 177 * s ^ 2 + 444 * s + 274) /
    (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120)
noncomputable def padeR6 (s : ℝ) : ℝ :=
  (s ^ 5 + 35 * s ^ 4 + 416 * s ^ 3 + 2016 * s ^ 2 + 3708 * s + 1764) /
    (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720)

theorem padeR1_lemmas :
    Tendsto (fun s => E1 s - Real.exp (-s) * padeR1 s) atTop (𝓝 0) ∧
    ∀ s, 0 < s → Real.exp (-s) * padeR1 s < E1 s := by
  apply e1_pade_engine (R' := fun s => -1 / (s + 1) ^ 2)
  · intro s hs
    have hden : (s + 1 : ℝ) ≠ 0 := by linarith
    convert (hasDerivAt_const s (1 : ℝ)).fun_div ((hasDerivAt_id s).add_const 1) hden using 1
    · ext y; simp [padeR1]
    · simp
  · intro s hs
    unfold padeR1
    have hden : (s + 1 : ℝ) ≠ 0 := by linarith
    have hEq : 1 / s + -1 / (s + 1) ^ 2 - 1 / (s + 1) = 1 / (s * (s + 1) ^ 2) := by
      field_simp [hs.ne', hden]; ring
    rw [hEq]; positivity
  · exact tendsto_exp_neg_mul_of_bdd (C := 1)
      (fun s hs => by unfold padeR1; positivity)
      (fun s hs => by unfold padeR1; rw [div_le_iff₀ (by linarith)]; linarith)

theorem padeR2_lemmas :
    Tendsto (fun s => E1 s - Real.exp (-s) * padeR2 s) atTop (𝓝 0) ∧
    ∀ s, 0 < s → Real.exp (-s) * padeR2 s < E1 s := by
  apply e1_pade_engine (R' := fun s => -(s ^ 2 + 6 * s + 10) / (s ^ 2 + 4 * s + 2) ^ 2)
  · intro s hs
    have hden : (s ^ 2 + 4 * s + 2 : ℝ) ≠ 0 := by positivity
    have hn : HasDerivAt (fun y : ℝ => y + 3) 1 s := (hasDerivAt_id s).add_const 3
    have hd : HasDerivAt (fun y : ℝ => y ^ 2 + 4 * y + 2) (2 * s + 4) s := by
      convert ((hasDerivAt_pow 2 s).add ((hasDerivAt_id s).const_mul 4)).add_const 2 using 1
      · ext y; simp [Pi.add_apply]
      · norm_num
    convert hn.fun_div hd hden using 1
    · ext y; simp [padeR2]
    · ring
  · intro s hs
    unfold padeR2
    have hden : (s ^ 2 + 4 * s + 2 : ℝ) ≠ 0 := by positivity
    have hEq : 1 / s + -(s ^ 2 + 6 * s + 10) / (s ^ 2 + 4 * s + 2) ^ 2 -
        (s + 3) / (s ^ 2 + 4 * s + 2) = 4 / (s * (s ^ 2 + 4 * s + 2) ^ 2) := by
      field_simp [hs.ne', hden]; ring
    rw [hEq]; positivity
  · exact tendsto_exp_neg_mul_of_bdd (C := 2)
      (fun s hs => by unfold padeR2; positivity)
      (fun s hs => by unfold padeR2; rw [div_le_iff₀ (by positivity)]; nlinarith)

theorem padeR3_lemmas :
    Tendsto (fun s => E1 s - Real.exp (-s) * padeR3 s) atTop (𝓝 0) ∧
    ∀ s, 0 < s → Real.exp (-s) * padeR3 s < E1 s := by
  apply e1_pade_engine (R' := fun s =>
      ((2 * s + 8) * (s ^ 3 + 9 * s ^ 2 + 18 * s + 6) -
        (s ^ 2 + 8 * s + 11) * (3 * s ^ 2 + 18 * s + 18)) /
        (s ^ 3 + 9 * s ^ 2 + 18 * s + 6) ^ 2)
  · intro s hs
    have hden : (s ^ 3 + 9 * s ^ 2 + 18 * s + 6 : ℝ) ≠ 0 := by positivity
    have hn : HasDerivAt (fun y : ℝ => y ^ 2 + 8 * y + 11) (2 * s + 8) s := by
      convert ((hasDerivAt_pow 2 s).add ((hasDerivAt_id s).const_mul 8)).add_const 11 using 1
      · ext y; simp [Pi.add_apply]
      · norm_num
    have hd : HasDerivAt (fun y : ℝ => y ^ 3 + 9 * y ^ 2 + 18 * y + 6) (3 * s ^ 2 + 18 * s + 18) s := by
      convert (((hasDerivAt_pow 3 s).add ((hasDerivAt_pow 2 s).const_mul 9)).add
        ((hasDerivAt_id s).const_mul 18)).add_const 6 using 1
      · ext y; simp [Pi.add_apply]
      · norm_num; ring
    exact hn.fun_div hd hden
  · intro s hs
    unfold padeR3
    have hden : (s ^ 3 + 9 * s ^ 2 + 18 * s + 6 : ℝ) ≠ 0 := by positivity
    have hEq : 1 / s +
        ((2 * s + 8) * (s ^ 3 + 9 * s ^ 2 + 18 * s + 6) -
          (s ^ 2 + 8 * s + 11) * (3 * s ^ 2 + 18 * s + 18)) /
          (s ^ 3 + 9 * s ^ 2 + 18 * s + 6) ^ 2 -
        (s ^ 2 + 8 * s + 11) / (s ^ 3 + 9 * s ^ 2 + 18 * s + 6) =
        36 / (s * (s ^ 3 + 9 * s ^ 2 + 18 * s + 6) ^ 2) := by
      field_simp [hs.ne', hden]; ring
    rw [hEq]; positivity
  · exact tendsto_exp_neg_mul_of_bdd (C := 2)
      (fun s hs => by unfold padeR3; positivity)
      (fun s hs => by
        unfold padeR3; rw [div_le_iff₀ (by positivity)]
        have h1 : 0 ≤ s - 1 := by linarith
        nlinarith [sq_nonneg s, pow_nonneg (by linarith : 0 ≤ s) 3])

theorem padeR4_lemmas :
    Tendsto (fun s => E1 s - Real.exp (-s) * padeR4 s) atTop (𝓝 0) ∧
    ∀ s, 0 < s → Real.exp (-s) * padeR4 s < E1 s := by
  apply e1_pade_engine (R' := fun s =>
      ((3 * s ^ 2 + 30 * s + 58) * (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24) -
        (s ^ 3 + 15 * s ^ 2 + 58 * s + 50) * (4 * s ^ 3 + 48 * s ^ 2 + 144 * s + 96)) /
        (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24) ^ 2)
  · intro s hs
    have hden : (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24 : ℝ) ≠ 0 := by positivity
    have hn : HasDerivAt (fun y : ℝ => y ^ 3 + 15 * y ^ 2 + 58 * y + 50)
        (3 * s ^ 2 + 30 * s + 58) s := by
      convert (((hasDerivAt_pow 3 s).add ((hasDerivAt_pow 2 s).const_mul 15)).add
        ((hasDerivAt_id s).const_mul 58)).add_const 50 using 1
      · ext y; simp [Pi.add_apply]
      · norm_num; ring
    have hd : HasDerivAt (fun y : ℝ => y ^ 4 + 16 * y ^ 3 + 72 * y ^ 2 + 96 * y + 24)
        (4 * s ^ 3 + 48 * s ^ 2 + 144 * s + 96) s := by
      convert ((((hasDerivAt_pow 4 s).add ((hasDerivAt_pow 3 s).const_mul 16)).add
        ((hasDerivAt_pow 2 s).const_mul 72)).add ((hasDerivAt_id s).const_mul 96)).add_const 24 using 1
      · ext y; simp [Pi.add_apply]
      · norm_num; ring
    exact hn.fun_div hd hden
  · intro s hs
    unfold padeR4
    have hden : (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24 : ℝ) ≠ 0 := by positivity
    have hEq : 1 / s +
        ((3 * s ^ 2 + 30 * s + 58) * (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24) -
          (s ^ 3 + 15 * s ^ 2 + 58 * s + 50) * (4 * s ^ 3 + 48 * s ^ 2 + 144 * s + 96)) /
          (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24) ^ 2 -
        (s ^ 3 + 15 * s ^ 2 + 58 * s + 50) / (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24) =
        576 / (s * (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24) ^ 2) := by
      field_simp [hs.ne', hden]; ring
    rw [hEq]; positivity
  · exact tendsto_exp_neg_mul_of_bdd (C := 3)
      (fun s hs => by unfold padeR4; positivity)
      (fun s hs => by
        unfold padeR4; rw [div_le_iff₀ (by positivity)]
        have h : 0 ≤ 3 * (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24) -
            (s ^ 3 + 15 * s ^ 2 + 58 * s + 50) := by
          have hs0 : 0 ≤ s := by linarith
          have h1 : 3 * (s ^ 4 + 16 * s ^ 3 + 72 * s ^ 2 + 96 * s + 24) -
              (s ^ 3 + 15 * s ^ 2 + 58 * s + 50) =
              3 * s ^ 4 + 47 * s ^ 3 + 201 * s ^ 2 + 230 * s + 22 := by ring
          rw [h1]; positivity
        linarith)

theorem padeR5_lemmas :
    Tendsto (fun s => E1 s - Real.exp (-s) * padeR5 s) atTop (𝓝 0) ∧
    ∀ s, 0 < s → Real.exp (-s) * padeR5 s < E1 s := by
  apply e1_pade_engine (R' := fun s =>
      ((4 * s ^ 3 + 72 * s ^ 2 + 354 * s + 444) *
          (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120) -
        (s ^ 4 + 24 * s ^ 3 + 177 * s ^ 2 + 444 * s + 274) *
          (5 * s ^ 4 + 100 * s ^ 3 + 600 * s ^ 2 + 1200 * s + 600)) /
        (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120) ^ 2)
  · intro s hs
    have hden : (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120 : ℝ) ≠ 0 := by positivity
    have hn : HasDerivAt (fun y : ℝ => y ^ 4 + 24 * y ^ 3 + 177 * y ^ 2 + 444 * y + 274)
        (4 * s ^ 3 + 72 * s ^ 2 + 354 * s + 444) s := by
      convert ((((hasDerivAt_pow 4 s).add ((hasDerivAt_pow 3 s).const_mul 24)).add
        ((hasDerivAt_pow 2 s).const_mul 177)).add ((hasDerivAt_id s).const_mul 444)).add_const 274 using 1
      · ext y; simp [Pi.add_apply]
      · norm_num; ring
    have hd : HasDerivAt (fun y : ℝ => y ^ 5 + 25 * y ^ 4 + 200 * y ^ 3 + 600 * y ^ 2 + 600 * y + 120)
        (5 * s ^ 4 + 100 * s ^ 3 + 600 * s ^ 2 + 1200 * s + 600) s := by
      convert (((((hasDerivAt_pow 5 s).add ((hasDerivAt_pow 4 s).const_mul 25)).add
        ((hasDerivAt_pow 3 s).const_mul 200)).add ((hasDerivAt_pow 2 s).const_mul 600)).add
        ((hasDerivAt_id s).const_mul 600)).add_const 120 using 1
      · ext y; simp [Pi.add_apply]
      · norm_num; ring
    exact hn.fun_div hd hden
  · intro s hs
    unfold padeR5
    have hden : (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120 : ℝ) ≠ 0 := by positivity
    have hEq : 1 / s +
        ((4 * s ^ 3 + 72 * s ^ 2 + 354 * s + 444) *
            (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120) -
          (s ^ 4 + 24 * s ^ 3 + 177 * s ^ 2 + 444 * s + 274) *
            (5 * s ^ 4 + 100 * s ^ 3 + 600 * s ^ 2 + 1200 * s + 600)) /
          (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120) ^ 2 -
        (s ^ 4 + 24 * s ^ 3 + 177 * s ^ 2 + 444 * s + 274) /
          (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120) =
        14400 / (s * (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120) ^ 2) := by
      field_simp [hs.ne', hden]; ring
    rw [hEq]; positivity
  · exact tendsto_exp_neg_mul_of_bdd (C := 3)
      (fun s hs => by unfold padeR5; positivity)
      (fun s hs => by
        unfold padeR5; rw [div_le_iff₀ (by positivity)]
        have h : 0 ≤ 3 * (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120) -
            (s ^ 4 + 24 * s ^ 3 + 177 * s ^ 2 + 444 * s + 274) := by
          have hs0 : 0 ≤ s := by linarith
          have h1 : 3 * (s ^ 5 + 25 * s ^ 4 + 200 * s ^ 3 + 600 * s ^ 2 + 600 * s + 120) -
              (s ^ 4 + 24 * s ^ 3 + 177 * s ^ 2 + 444 * s + 274) =
              3 * s ^ 5 + 74 * s ^ 4 + 576 * s ^ 3 + 1623 * s ^ 2 + 1356 * s + 86 := by ring
          rw [h1]; positivity
        linarith)

theorem padeR6_lemmas :
    Tendsto (fun s => E1 s - Real.exp (-s) * padeR6 s) atTop (𝓝 0) ∧
    ∀ s, 0 < s → Real.exp (-s) * padeR6 s < E1 s := by
  apply e1_pade_engine (R' := fun s =>
      ((5 * s ^ 4 + 140 * s ^ 3 + 1248 * s ^ 2 + 4032 * s + 3708) *
          (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720) -
        (s ^ 5 + 35 * s ^ 4 + 416 * s ^ 3 + 2016 * s ^ 2 + 3708 * s + 1764) *
          (6 * s ^ 5 + 180 * s ^ 4 + 1800 * s ^ 3 + 7200 * s ^ 2 + 10800 * s + 4320)) /
        (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720) ^ 2)
  · intro s hs
    have hden : (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720 : ℝ) ≠ 0 := by
      positivity
    have hn : HasDerivAt
        (fun y : ℝ => y ^ 5 + 35 * y ^ 4 + 416 * y ^ 3 + 2016 * y ^ 2 + 3708 * y + 1764)
        (5 * s ^ 4 + 140 * s ^ 3 + 1248 * s ^ 2 + 4032 * s + 3708) s := by
      convert (((((hasDerivAt_pow 5 s).add ((hasDerivAt_pow 4 s).const_mul 35)).add
        ((hasDerivAt_pow 3 s).const_mul 416)).add ((hasDerivAt_pow 2 s).const_mul 2016)).add
        ((hasDerivAt_id s).const_mul 3708)).add_const 1764 using 1
      · ext y; simp [Pi.add_apply]
      · norm_num; ring
    have hd : HasDerivAt
        (fun y : ℝ => y ^ 6 + 36 * y ^ 5 + 450 * y ^ 4 + 2400 * y ^ 3 + 5400 * y ^ 2 + 4320 * y + 720)
        (6 * s ^ 5 + 180 * s ^ 4 + 1800 * s ^ 3 + 7200 * s ^ 2 + 10800 * s + 4320) s := by
      convert ((((((hasDerivAt_pow 6 s).add ((hasDerivAt_pow 5 s).const_mul 36)).add
        ((hasDerivAt_pow 4 s).const_mul 450)).add ((hasDerivAt_pow 3 s).const_mul 2400)).add
        ((hasDerivAt_pow 2 s).const_mul 5400)).add ((hasDerivAt_id s).const_mul 4320)).add_const 720 using 1
      · ext y; simp [Pi.add_apply]
      · norm_num; ring
    exact hn.fun_div hd hden
  · intro s hs
    unfold padeR6
    have hden : (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720 : ℝ) ≠ 0 := by
      positivity
    have hEq : 1 / s +
        ((5 * s ^ 4 + 140 * s ^ 3 + 1248 * s ^ 2 + 4032 * s + 3708) *
            (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720) -
          (s ^ 5 + 35 * s ^ 4 + 416 * s ^ 3 + 2016 * s ^ 2 + 3708 * s + 1764) *
            (6 * s ^ 5 + 180 * s ^ 4 + 1800 * s ^ 3 + 7200 * s ^ 2 + 10800 * s + 4320)) /
          (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720) ^ 2 -
        (s ^ 5 + 35 * s ^ 4 + 416 * s ^ 3 + 2016 * s ^ 2 + 3708 * s + 1764) /
          (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720) =
        518400 / (s * (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720) ^ 2) := by
      field_simp [hs.ne', hden]; ring
    rw [hEq]; positivity
  · exact tendsto_exp_neg_mul_of_bdd (C := 3)
      (fun s hs => by unfold padeR6; positivity)
      (fun s hs => by
        unfold padeR6; rw [div_le_iff₀ (by positivity)]
        have h : 0 ≤ 3 * (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720) -
            (s ^ 5 + 35 * s ^ 4 + 416 * s ^ 3 + 2016 * s ^ 2 + 3708 * s + 1764) := by
          have hs0 : 0 ≤ s := by linarith
          have h1 : 3 * (s ^ 6 + 36 * s ^ 5 + 450 * s ^ 4 + 2400 * s ^ 3 + 5400 * s ^ 2 + 4320 * s + 720) -
              (s ^ 5 + 35 * s ^ 4 + 416 * s ^ 3 + 2016 * s ^ 2 + 3708 * s + 1764) =
              3 * s ^ 6 + 107 * s ^ 5 + 1315 * s ^ 4 + 6784 * s ^ 3 + 14184 * s ^ 2 + 9252 * s + 396 := by ring
          rw [h1]; positivity
        linarith)

lemma E1_gt_exp_mul_padeR1 {s : ℝ} (hs : 0 < s) : Real.exp (-s) * padeR1 s < E1 s := padeR1_lemmas.2 s hs
lemma E1_gt_exp_mul_padeR2 {s : ℝ} (hs : 0 < s) : Real.exp (-s) * padeR2 s < E1 s := padeR2_lemmas.2 s hs
lemma E1_gt_exp_mul_padeR3 {s : ℝ} (hs : 0 < s) : Real.exp (-s) * padeR3 s < E1 s := padeR3_lemmas.2 s hs
lemma E1_gt_exp_mul_padeR4 {s : ℝ} (hs : 0 < s) : Real.exp (-s) * padeR4 s < E1 s := padeR4_lemmas.2 s hs
lemma E1_gt_exp_mul_padeR5 {s : ℝ} (hs : 0 < s) : Real.exp (-s) * padeR5 s < E1 s := padeR5_lemmas.2 s hs
lemma E1_gt_exp_mul_padeR6 {s : ℝ} (hs : 0 < s) : Real.exp (-s) * padeR6 s < E1 s := padeR6_lemmas.2 s hs

lemma E1_pos {s : ℝ} (hs : 0 < s) : 0 < E1 s :=
  lt_trans (mul_pos (Real.exp_pos _) (by unfold padeR1; positivity)) (E1_gt_exp_mul_padeR1 hs)

/-! ### Section 4: Euler–Mascheroni Constant `γ < 5773/10000` & Global Small-`s` `E₁(s)` Bounds -/

/-- Continuous extension of `(1 - e^{-t}) / t` at `t = 0` with value `1`. -/
noncomputable def einIntegrand (t : ℝ) : ℝ :=
  if t = 0 then 1 else (1 - Real.exp (-t)) / t

lemma continuous_einIntegrand : Continuous einIntegrand := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases h0 : t₀ = 0
  · subst h0
    rw [ContinuousAt, show einIntegrand 0 = 1 by simp [einIntegrand]]
    have hderiv : HasDerivAt (fun t : ℝ => -Real.exp (-t)) 1 0 := by
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
        convert (hasDerivAt_neg (0 : ℝ)).exp using 1; norm_num
      convert hexp.neg using 1; norm_num
    have hslope := hderiv.tendsto_slope_zero
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hslope ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    by_cases ht0 : t = 0
    · subst ht0; simpa [einIntegrand] using hε
    · have ht_dist : dist t 0 < δ := Metric.mem_ball.mp ht
      have h1 := hball ht0 ht_dist
      have hEq : einIntegrand t = t⁻¹ • (-Real.exp (-(0 + t)) - -Real.exp (-0)) := by
        simp only [einIntegrand, ht0, ↓reduceIte, zero_add, neg_zero, Real.exp_zero, smul_eq_mul]
        ring
      rw [hEq]
      exact h1
  · have hev : einIntegrand =ᶠ[𝓝 t₀] fun t => (1 - Real.exp (-t)) / t := by
      filter_upwards [isOpen_ne.mem_nhds h0] with t ht
      simp [einIntegrand, ht]
    have hc : ContinuousAt (fun t : ℝ => (1 - Real.exp (-t)) / t) t₀ :=
      (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp continuousAt_neg)).div
        continuousAt_id h0
    exact hc.congr hev.symm

/-- Euler–Mascheroni constant `γ = ∫_0^1 (1 - e^{-t})/t dt - E₁(1)`. -/
noncomputable def gammaEuler : ℝ :=
  (∫ t in (0 : ℝ)..1, einIntegrand t) - E1 1

/-- Exact global identity `E₁(s) = -γ - log s + ∫_0^s (1 - e^{-t})/t dt` for all `s > 0`. -/
theorem E1_eq_neg_gamma_sub_log_add_ein {s : ℝ} (hs : 0 < s) :
    E1 s = -gammaEuler - Real.log s + ∫ t in (0 : ℝ)..s, einIntegrand t := by
  let F : ℝ → ℝ := fun x => E1 x + Real.log x - ∫ t in (0 : ℝ)..x, einIntegrand t
  have hF1 : F 1 = -gammaEuler := by simp [F, gammaEuler]
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F 0 x := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have h1 := hasDerivAt_E1 hx0
    have h2 := Real.hasDerivAt_log hx0.ne'
    have h3 := intervalIntegral.integral_hasDerivAt_right
      (continuous_einIntegrand.intervalIntegrable 0 x)
      (continuous_einIntegrand.stronglyMeasurableAtFilter volume (𝓝 x))
      continuous_einIntegrand.continuousAt
    convert (h1.add h2).sub h3 using 1
    simp only [einIntegrand, hx0.ne', ↓reduceIte]
    field_simp [hx0.ne']; ring
  have hmono : MonotoneOn F (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(hderiv x (interior_subset hx)).deriv]
  have hanti : AntitoneOn F (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(hderiv x (interior_subset hx)).deriv]
  have hconst : F s = F 1 := by
    rcases le_total s 1 with hle | hle
    · exact le_antisymm (hmono hs (by norm_num) hle) (hanti hs (by norm_num) hle)
    · exact le_antisymm (hanti (by norm_num) hs hle) (hmono (by norm_num) hs hle)
  rw [hF1] at hconst
  dsimp only [F] at hconst
  linarith

/-- Real harmonic number `H_n = ∑_{k=1}^n 1 / k`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

/-- Euler's integral representation of `H_n`: `H_n = ∫_0^n (1/n) ∑_{j=0}^{n-1} (1 - t/n)^j dt`. -/
lemma harmonicReal_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    harmonicReal n = ∫ t in (0 : ℝ)..(n : ℝ),
      ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (1 - t / (n : ℝ)) ^ j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ j : ℕ,
      ∫ t in (0 : ℝ)..(n : ℝ), (n : ℝ)⁻¹ * (1 - t / (n : ℝ)) ^ j = 1 / ((j + 1 : ℕ) : ℝ) := by
    intro j
    let G : ℝ → ℝ := fun t => -((1 - t / (n : ℝ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)
    have hG : ∀ t ∈ uIcc (0 : ℝ) (n : ℝ),
        HasDerivAt G ((n : ℝ)⁻¹ * (1 - t / (n : ℝ)) ^ j) t := by
      intro t _
      have hlin : HasDerivAt (fun y : ℝ => 1 - y / (n : ℝ)) (-(n : ℝ)⁻¹) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const (n : ℝ)).const_sub 1
      have hp : HasDerivAt (fun y : ℝ => (1 - y / (n : ℝ)) ^ (j + 1))
          (((j + 1 : ℕ) : ℝ) * (1 - t / (n : ℝ)) ^ j * (-(n : ℝ)⁻¹)) t := by
        convert hlin.pow (j + 1) using 1
        simp
      have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      convert (hp.neg).div_const ((j + 1 : ℕ) : ℝ) using 1
      field_simp [hne, hn_pos.ne']
    have hint : IntervalIntegrable (fun t : ℝ => (n : ℝ)⁻¹ * (1 - t / (n : ℝ)) ^ j) volume 0 (n : ℝ) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    simp only [G, div_self hn_pos.ne', sub_self, zero_pow (Nat.succ_ne_zero j), neg_zero, zero_div,
      sub_zero, one_pow, zero_sub]
    ring
  unfold harmonicReal
  have hrew : (fun t : ℝ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (1 - t / (n : ℝ)) ^ j) =
      fun t => ∑ j ∈ Finset.range n, (n : ℝ)⁻¹ * (1 - t / (n : ℝ)) ^ j := by
    ext t; rw [Finset.mul_sum]
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => (hstep j).symm
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Key algebraic identity on `t > 0`: `(1/n) ∑_{j=0}^{n-1} (1 - t/n)^j = (1 - (1 - t/n)^n) / t`. -/
lemma poly_sum_eq_div {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (1 - t / (n : ℝ)) ^ j = (1 - (1 - t / (n : ℝ)) ^ n) / t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne : 1 - t / (n : ℝ) ≠ 1 := by
    intro h
    have : t / (n : ℝ) = 0 := by linarith
    exact ht ((div_eq_zero_iff.mp this).resolve_right hn_pos.ne')
  rw [geom_sum_eq hne]
  have h1 : (1 - t / (n : ℝ)) - 1 = -(t / (n : ℝ)) := by ring
  rw [h1]
  field_simp [hn_pos.ne', ht]
  ring

/-- Elementary bound `(1 - t / n)^n ≤ e^{-t}` for `0 ≤ t ≤ n`. -/
lemma one_sub_div_pow_le_exp {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (_ht0 : 0 ≤ t) (htn : t ≤ n) :
    (1 - t / (n : ℝ)) ^ n ≤ Real.exp (-t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbase_nn : 0 ≤ 1 - t / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact htn
  have hbase_le : 1 - t / (n : ℝ) ≤ Real.exp (-(t / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-(t / (n : ℝ)))]
  calc (1 - t / (n : ℝ)) ^ n
      ≤ (Real.exp (-(t / (n : ℝ)))) ^ n := pow_le_pow_left₀ hbase_nn hbase_le n
    _ = Real.exp ((n : ℝ) * -(t / (n : ℝ))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-t) := by congr 1; field_simp [hn_pos.ne']

/-- Elementary bound `e^{-t} - (1 - t/n)^n ≤ (t^2 / (2n)) * e^{-t/2}` for `n ≥ 2` and `0 ≤ t ≤ n`. -/
lemma exp_sub_one_sub_div_pow_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (htn : t ≤ n) :
    Real.exp (-t) - (1 - t / (n : ℝ)) ^ n ≤ t ^ 2 / (2 * (n : ℝ)) * Real.exp (-(t / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set a : ℝ := Real.exp (-(t / (n : ℝ)))
  set b : ℝ := 1 - t / (n : ℝ)
  have hb_nn : 0 ≤ b := by dsimp [b]; rw [sub_nonneg, div_le_one hn_pos]; exact htn
  have hba : b ≤ a := by dsimp [a, b]; linarith [Real.add_one_le_exp (-(t / (n : ℝ)))]
  have ha_pow : a ^ n = Real.exp (-t) := by
    dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
  have hab_diff : a - b ≤ (t / (n : ℝ)) ^ 2 / 2 := by
    dsimp [a, b]
    rcases ht0.eq_or_lt with rfl | htp
    · simp
    · have h := exp_neg_lt_even2 (div_pos htp hn_pos)
      linarith
  -- `a^n - b^n = (a - b) * ∑_{j=0}^{n-1} a^j b^{n-1-j} ≤ (a - b) * n * a^{n-1}`
  have hgeom : a ^ n - b ^ n ≤ (a - b) * ((n : ℝ) * a ^ (n - 1)) := by
    have hfac : a ^ n - b ^ n = (a - b) * ∑ j ∈ Finset.range n, a ^ j * b ^ (n - 1 - j) := by
      have := geom_sum₂_mul a b n
      linarith
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hba)
    calc ∑ j ∈ Finset.range n, a ^ j * b ^ (n - 1 - j)
        ≤ ∑ _j ∈ Finset.range n, a ^ (n - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < n := Finset.mem_range.mp hj
          calc a ^ j * b ^ (n - 1 - j)
              ≤ a ^ j * a ^ (n - 1 - j) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb_nn hba _) (pow_nonneg (le_of_lt (Real.exp_pos _)) _)
            _ = a ^ (j + (n - 1 - j)) := (pow_add a j (n - 1 - j)).symm
            _ = a ^ (n - 1) := by congr 1; omega
      _ = (n : ℝ) * a ^ (n - 1) := by simp
  have ha_exp : a ^ (n - 1) ≤ Real.exp (-(t / 2)) := by
    dsimp [a]; rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
    rw [hnm1]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hrew : ((n : ℝ) - 1) * -(t / (n : ℝ)) - -(t / 2) = -(t * ((n : ℝ) - 2) / (2 * (n : ℝ))) := by
      field_simp [hn_pos.ne']; ring
    have hnn : 0 ≤ t * ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
      have : 0 ≤ (n : ℝ) - 2 := by linarith
      positivity
    linarith
  rw [← ha_pow]
  calc a ^ n - b ^ n
      ≤ (a - b) * ((n : ℝ) * a ^ (n - 1)) := hgeom
    _ ≤ ((t / (n : ℝ)) ^ 2 / 2) * ((n : ℝ) * Real.exp (-(t / 2))) := by
        apply mul_le_mul hab_diff (mul_le_mul_of_nonneg_left ha_exp (le_of_lt hn_pos))
        · exact mul_nonneg (le_of_lt hn_pos) (pow_nonneg (le_of_lt (Real.exp_pos _)) _)
        · positivity
    _ = t ^ 2 / (2 * (n : ℝ)) * Real.exp (-(t / 2)) := by
        field_simp [hn_pos.ne']

/-- Exact identity for `(H_n - log n) - γ` (`n ≥ 1`):
    `(H_n - log n) - γ = ∫_0^n (e^{-t} - (1 - t/n)^n) / t dt + E₁(n)`. -/
lemma harmonic_sub_log_sub_gammaEuler {n : ℕ} (hn : 1 ≤ n) :
    harmonicReal n - Real.log (n : ℝ) - gammaEuler =
      (∫ t in (0 : ℝ)..(n : ℝ),
        (((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (1 - t / (n : ℝ)) ^ j) - einIntegrand t)) + E1 (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [E1_eq_neg_gamma_sub_log_add_ein hn_pos, harmonicReal_eq_integral hn]
  have hcontP : Continuous (fun t : ℝ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (1 - t / (n : ℝ)) ^ j) := by
    fun_prop
  have hsub := intervalIntegral.integral_sub
    (hcontP.intervalIntegrable (μ := volume) (0 : ℝ) (n : ℝ))
    (continuous_einIntegrand.intervalIntegrable (μ := volume) (0 : ℝ) (n : ℝ))
  rw [hsub]
  ring

/-- Limit theorem: `H_n - log n → γ` as `n → ∞`. -/
theorem tendsto_harmonic_sub_log_gammaEuler :
    Tendsto (fun n : ℕ => harmonicReal n - Real.log (n : ℝ)) atTop (𝓝 gammaEuler) := by
  suffices h0 : Tendsto (fun n : ℕ => harmonicReal n - Real.log (n : ℝ) - gammaEuler) atTop (𝓝 0) by
    simpa using h0.add_const gammaEuler
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (3 : ℝ) / (n : ℝ)) atTop (𝓝 0) from by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (3 : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [harmonic_sub_log_sub_gammaEuler (by omega)]
    have hE1_nn : 0 ≤ E1 (n : ℝ) := E1_nonneg hn_pos
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..(n : ℝ),
        (((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (1 - t / (n : ℝ)) ^ j) - einIntegrand t) := by
      refine intervalIntegral.integral_nonneg (le_of_lt hn_pos) fun t ht => ?_
      rcases ht.1.eq_or_lt with rfl | htp
      · simp [einIntegrand, hn_pos.ne']
      · rw [poly_sum_eq_div (by omega) htp.ne']
        simp only [einIntegrand, htp.ne', ↓reduceIte, sub_nonneg]
        apply div_le_div_of_nonneg_right _ (le_of_lt htp)
        linarith [one_sub_div_pow_le_exp (by omega) (le_of_lt htp) ht.2]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [harmonic_sub_log_sub_gammaEuler (by omega)]
    have hE1_le : E1 (n : ℝ) ≤ 1 / (n : ℝ) := by
      have h1 := E1_le_exp_div hn_pos
      have hexp : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact le_trans h1 (div_le_div_of_nonneg_right hexp (le_of_lt hn_pos))
    have hint_le : (∫ t in (0 : ℝ)..(n : ℝ),
        (((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (1 - t / (n : ℝ)) ^ j) - einIntegrand t)) ≤
        ∫ t in (0 : ℝ)..(n : ℝ), t / (2 * (n : ℝ)) * Real.exp (-(t / 2)) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hn_pos)
        ((Continuous.intervalIntegrable (by fun_prop) _ _).sub (continuous_einIntegrand.intervalIntegrable _ _))
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
      rcases ht.1.eq_or_lt with rfl | htp
      · simp [einIntegrand, hn_pos.ne']
      · rw [poly_sum_eq_div (by omega) htp.ne']
        simp only [einIntegrand, htp.ne', ↓reduceIte]
        have hrew : (1 - (1 - t / (n : ℝ)) ^ n) / t - (1 - Real.exp (-t)) / t =
            (Real.exp (-t) - (1 - t / (n : ℝ)) ^ n) / t := by ring
        rw [hrew, div_le_iff₀ htp]
        have hb := exp_sub_one_sub_div_pow_le hn (le_of_lt htp) ht.2
        have hmul : t / (2 * (n : ℝ)) * Real.exp (-(t / 2)) * t =
            t ^ 2 / (2 * (n : ℝ)) * Real.exp (-(t / 2)) := by ring
        linarith
    have hcalc : ∫ t in (0 : ℝ)..(n : ℝ), t / (2 * (n : ℝ)) * Real.exp (-(t / 2)) ≤ 2 / (n : ℝ) := by
      let G : ℝ → ℝ := fun t => -((t + 2) * Real.exp (-(t / 2))) / (n : ℝ)
      have hG : ∀ t ∈ uIcc (0 : ℝ) (n : ℝ),
          HasDerivAt G (t / (2 * (n : ℝ)) * Real.exp (-(t / 2))) t := by
        intro t _
        have hlin : HasDerivAt (fun y : ℝ => y + 2) 1 t := (hasDerivAt_id t).add_const 2
        have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y / 2))) (-(1 / 2) * Real.exp (-(t / 2))) t := by
          have h1 : HasDerivAt (fun y : ℝ => -(y / 2)) (-(1 / 2)) t := by
            convert ((hasDerivAt_id t).div_const (2 : ℝ)).neg using 1
            ext y; simp [Pi.neg_apply]
          convert h1.exp using 1; ring
        convert ((hlin.mul hexp).neg).div_const (n : ℝ) using 1
        field_simp [hn_pos.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [G, zero_add, zero_div, neg_zero, Real.exp_zero, mul_one]
      have hpos_term : 0 ≤ ((n : ℝ) + 2) * Real.exp (-((n : ℝ) / 2)) / (n : ℝ) := by positivity
      have hrew : -(((n : ℝ) + 2) * Real.exp (-((n : ℝ) / 2))) / (n : ℝ) - (-2 / (n : ℝ)) =
          2 / (n : ℝ) - ((n : ℝ) + 2) * Real.exp (-((n : ℝ) / 2)) / (n : ℝ) := by ring
      linarith
    have hsum : 2 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
    linarith

/-- Strict monotonicity `H_n - log(n + 1/2) ↓ γ`. -/
theorem harmonic_sub_log_half_strictAnti :
    StrictAnti (fun n : ℕ => harmonicReal (n + 1) - Real.log ((n + 1 : ℝ) + 1 / 2)) := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  have hH : harmonicReal (n + 2) = harmonicReal (n + 1) + 1 / ((n + 2 : ℕ) : ℝ) := by
    unfold harmonicReal; rw [Finset.sum_range_succ]
  rw [hH]
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 + 1 / 2) + 1 := by push_cast; ring
  have hcast2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast, hcast2]
  have hp1 : 0 < (n : ℝ) + 1 + 1 / 2 := by positivity
  have hp2 : 0 < ((n : ℝ) + 1 + 1 / 2) + 1 := by positivity
  set z : ℝ := (((n : ℝ) + 1 + 1 / 2) + 1) / ((n : ℝ) + 1 + 1 / 2)
  have hz : 1 < z := by dsimp [z]; rw [one_lt_div hp1]; linarith
  have hlog_eq : Real.log (((n : ℝ) + 1 + 1 / 2) + 1) - Real.log ((n : ℝ) + 1 + 1 / 2) = Real.log z := by
    dsimp [z]; exact (Real.log_div hp2.ne' hp1.ne').symm
  have hser := log_gt_series hz 0
  unfold logSeriesPartial at hser
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hser
  have hw : (z - 1) / (z + 1) = 1 / (2 * ((n : ℝ) + 2)) := by
    dsimp [z]
    have hne : (n : ℝ) + 1 + 1 / 2 ≠ 0 := hp1.ne'
    have hne2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne, hne2]; ring
  rw [hw] at hser
  norm_num at hser
  have hlt : 1 / ((n : ℝ) + 2) < Real.log z := by
    have hrew : 2 * (((n : ℝ) + 2)⁻¹ * (1 / 2)) = 1 / ((n : ℝ) + 2) := by
      have : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [this]
    linarith
  linarith

theorem gammaEuler_lt_harmonic_sub_log_half {n : ℕ} (hn : 1 ≤ n) :
    gammaEuler < harmonicReal n - Real.log ((n : ℝ) + 1 / 2) := by
  let a : ℕ → ℝ := fun k => harmonicReal (k + 1) - Real.log ((k + 1 : ℝ) + 1 / 2)
  have hlim_shift : Tendsto (fun k : ℕ => harmonicReal (k + 1) - Real.log ((k + 1 : ℕ) : ℝ)) atTop (𝓝 gammaEuler) :=
    tendsto_harmonic_sub_log_gammaEuler.comp (tendsto_add_atTop_nat 1)
  have hdiff_lim : Tendsto (fun k : ℕ => Real.log (((k + 1 : ℝ) + 1 / 2) / (k + 1 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 1 + (1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (1 / 2 : ℝ)
    rw [add_zero] at h1
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    refine h2.congr fun k => ?_
    dsimp only [Function.comp_apply]
    congr 1
    have hkp : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hkp]
  have ha_lim : Tendsto a atTop (𝓝 gammaEuler) := by
    have hsub := hlim_shift.sub hdiff_lim
    rw [sub_zero] at hsub
    refine hsub.congr fun k => ?_
    dsimp [a]
    have hkp : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hkp2 : (0 : ℝ) < (k + 1 : ℝ) + 1 / 2 := by positivity
    rw [Real.log_div hkp2.ne' hkp.ne']
    push_cast; ring
  have hk_lt : a n < a (n - 1) := harmonic_sub_log_half_strictAnti (by omega)
  have hle : gammaEuler ≤ a n := by
    refine le_of_tendsto ha_lim ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    rcases hk.eq_or_lt with rfl | hgt
    · exact le_rfl
    · exact le_of_lt (harmonic_sub_log_half_strictAnti hgt)
  have hrew : a (n - 1) = harmonicReal n - Real.log ((n : ℝ) + 1 / 2) := by
    dsimp [a]
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [h1]
    have h2 : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast h1
    rw [h2]
  linarith

/-- **Pure-`ℚ` Upper Bound on Euler's Constant:** `γ < H_32 - log(65/2) < 5773 / 10000`. -/
theorem gammaEuler_lt_5773_div_10000 : gammaEuler < 5773 / 10000 := by
  have h1 := gammaEuler_lt_harmonic_sub_log_half (n := 32) (by omega)
  have hlog2_lb : (69314 / 100000 : ℝ) < Real.log 2 := log_two_gt_sharp
  have hlog65 : (348120 / 100000 : ℝ) < Real.log ((32 : ℝ) + 1 / 2) := by
    have hc := log_one_add_gt_logLb3 (u := (1 / 64 : ℝ)) (by norm_num)
    have hmul : Real.log ((32 : ℝ) + 1 / 2) = 5 * Real.log 2 + Real.log (65 / 64) := by
      have hpow : (32 : ℝ) + 1 / 2 = (2 : ℝ) ^ 5 * (65 / 64) := by norm_num
      rw [hpow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    rw [hmul]; unfold logLb3 at hc; norm_num at hc; linarith
  have hH32 : harmonicReal 32 < (4058496 / 1000000 : ℝ) := by
    unfold harmonicReal
    norm_num [Finset.sum_range_succ]
  linarith

/-- **Global Small-`s` `E₁(s)` Lower Bound (Order 2):**
    For ALL `s > 0`, `-5773/10000 - log s + s - s^2 / 4 < E₁(s)`. -/
theorem E1_gt_smalls_order2 {s : ℝ} (hs : 0 < s) :
    -(5773 / 10000 : ℝ) - Real.log s + s - s ^ 2 / 4 < E1 s := by
  rw [E1_eq_neg_gamma_sub_log_add_ein hs]
  have hgamma := gammaEuler_lt_5773_div_10000
  have hint_gt : s - s ^ 2 / 4 < ∫ t in (0 : ℝ)..s, einIntegrand t := by
    have hpoly : ∫ t in (0 : ℝ)..s, (1 - t / 2) = s - s ^ 2 / 4 := by
      let G : ℝ → ℝ := fun t => t - t ^ 2 / 4
      have hG : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt G (1 - t / 2) t := fun t _ => by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (t / 2) t := by
          convert (hasDerivAt_pow 2 t).div_const (4 : ℝ) using 1; ring
        exact (hasDerivAt_id t).sub hsq
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [G]
    rw [← hpoly]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs
      (Continuous.continuousOn (by fun_prop)) continuous_einIntegrand.continuousOn ?_ ?_
    · intro t ht
      have htp : 0 < t := ht.1
      simp only [einIntegrand, htp.ne', ↓reduceIte]
      rw [le_div_iff₀ htp]
      have h := exp_neg_lt_even2 htp
      nlinarith
    · refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have htp : 0 < s / 2 := by linarith
      simp only [einIntegrand, htp.ne', ↓reduceIte]
      rw [lt_div_iff₀ htp]
      have h := exp_neg_lt_even2 htp
      nlinarith
  linarith

/-- **Global Small-`s` `E₁(s)` Lower Bound (Order 4):**
    For ALL `s > 0`, `-5773/10000 - log s + s - s^2 / 4 + s^3 / 18 - s^4 / 96 < E₁(s)`. -/
theorem E1_gt_smalls_order4 {s : ℝ} (hs : 0 < s) :
    -(5773 / 10000 : ℝ) - Real.log s + s - s ^ 2 / 4 + s ^ 3 / 18 - s ^ 4 / 96 < E1 s := by
  rw [E1_eq_neg_gamma_sub_log_add_ein hs]
  have hgamma := gammaEuler_lt_5773_div_10000
  have hint_gt : s - s ^ 2 / 4 + s ^ 3 / 18 - s ^ 4 / 96 < ∫ t in (0 : ℝ)..s, einIntegrand t := by
    have hpoly : ∫ t in (0 : ℝ)..s, (1 - t / 2 + t ^ 2 / 6 - t ^ 3 / 24) =
        s - s ^ 2 / 4 + s ^ 3 / 18 - s ^ 4 / 96 := by
      let G : ℝ → ℝ := fun t => t - t ^ 2 / 4 + t ^ 3 / 18 - t ^ 4 / 96
      have hG : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt G (1 - t / 2 + t ^ 2 / 6 - t ^ 3 / 24) t := fun t _ => by
        have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (t / 2) t := by
          convert (hasDerivAt_pow 2 t).div_const (4 : ℝ) using 1; ring
        have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 18) (t ^ 2 / 6) t := by
          convert (hasDerivAt_pow 3 t).div_const (18 : ℝ) using 1; ring
        have h4 : HasDerivAt (fun y : ℝ => y ^ 4 / 96) (t ^ 3 / 24) t := by
          convert (hasDerivAt_pow 4 t).div_const (96 : ℝ) using 1; ring
        exact (((hasDerivAt_id t).sub h2).add h3).sub h4
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [G]
    rw [← hpoly]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs
      (Continuous.continuousOn (by fun_prop)) continuous_einIntegrand.continuousOn ?_ ?_
    · intro t ht
      have htp : 0 < t := ht.1
      simp only [einIntegrand, htp.ne', ↓reduceIte]
      rw [le_div_iff₀ htp]
      have h := exp_neg_lt_even4 htp
      nlinarith
    · refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have htp : 0 < s / 2 := by linarith
      simp only [einIntegrand, htp.ne', ↓reduceIte]
      rw [lt_div_iff₀ htp]
      have h := exp_neg_lt_even4 htp
      nlinarith
  linarith

end ExtensionD
