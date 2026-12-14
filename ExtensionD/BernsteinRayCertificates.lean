module

public import ExtensionD.PadeAndTranscendentalBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Module 2: All `31/31` Exact Rational Bernstein & Shifted-Ray Certificates for Extension D

Complete, unconditional, zero-`sorry`, zero-`native_decide`, standard-axioms-only Lean 4.36
formalization of ALL `31/31` exact rational polynomial positivity certificates from
`anc/verify_extension_d.py` across all three regimes:

1. **Kernel-Reflected `List ℤ` Polynomial, Homogeneous Bernstein, & Shifted-Ray Engine:**
   Verifies exact polynomial identities (`polyEq`) and both numerator AND denominator positivity
   via `bernsteinFast` / `shiftRayFast` using `decide +kernel` (zero `native_decide`, strictly
   kernel-checked, standard axioms only).
2. **Canonical Extension D Scalar Functions:** `rOfY`, `D_fn`, `Z_k`, `Phi_k`, `g_k`, `B_k`,
   `dB_k`, `Delta3`, smooth cutoff `t0Smooth`, and `k = 2` magic cutoff `t0Magic` (`v = √(1 + 4y)`,
   `Z_2 ≡ 1 + 2y` identically).
3. **All `31/31` Exact Certificates (Checking BOTH Numerator & Denominator Positivity + Exact
   Endpoints + Zero Gaps):**
   - Regime 1a (`k ≥ 4`, `dB_k/dk ≥ dB_4 > 0`): `cert_01..cert_03` covering `(0, 2] ∪ [2, 4] ∪ [4, ∞)`.
   - Regime 1b (`k = 4`, `B_4 > (1/2) log(1 + r^2)`): `cert_04..cert_10` covering `(0, 1/2] ∪ [1/2, 1] ∪ [1, 2] ∪ [2, 4] ∪ [4, 8] ∪ [8, ∞)`.
   - Regime 2 (`k = 3`, exact `Z_3` + `Delta3 = 3y^2(27y^2+10y+1)/(1+3y)^4`): `cert_11..cert_21` covering `(0, 1/2] ∪ [1/2, 1] ∪ [1, 2] ∪ [2, 4] ∪ [4, 8] ∪ [8, 16] ∪ [16, ∞)`.
   - Regime 3 (`k = 2`, magic cutoff `v = √(1 + 4y) ∈ (1, ∞)`): `cert_22..cert_31` covering `(1, 3/2] ∪ [3/2, 2] ∪ [2, 3] ∪ [3, 4] ∪ [4, 5] ∪ [5, 10] ∪ [10, ∞)`.
4. **Master Unified Scalar Gap Theorem (`scalar_gap_all_kge2`):**
   For ALL `k ≥ 2` and ALL `y > 0`, `(1/2) log(1 + r(y)^2) < g_k(k, y, t0Opt k y)`.
-/

open scoped BigOperators
open Real Set

namespace ExtensionD

/-! ### Section 1: Kernel-Reflected `List ℤ` Polynomial, Bernstein & Shifted-Ray Engine -/

/-- Horner evaluation of a lowest-degree-first integer polynomial `p : List ℤ` at `x : ℝ`. -/
def evalPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c : ℝ) + x * evalPoly p x

/-- Homogeneous evaluation `∑_{j=0}^{n-1} b_j u^j v^{n-1-j}` of `bs : List ℤ`. -/
def evalHomog : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: rest, u, v => (c : ℝ) * v ^ rest.length + u * evalHomog rest u v

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (k : ℤ) (p : List ℤ) : List ℤ :=
  if k == 0 then [] else p.map (k * ·)

def polySub (p q : List ℤ) : List ℤ :=
  polyAdd p (q.map (-·))

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyTrim : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    match polyTrim p with
    | [] => if a == 0 then [] else [a]
    | q => a :: q

def polyEq (p q : List ℤ) : Bool :=
  polyTrim p == polyTrim q

def polyPad (p : List ℤ) (n : ℕ) : List ℤ :=
  p ++ List.replicate (n - p.length) 0

def compHomogStep (U V : List ℤ) : List ℤ → List ℤ → List ℤ → List ℤ
  | [], acc, _ => acc
  | c :: rest, acc, vp =>
    compHomogStep U V rest (polyAdd (polyMul U acc) (polyScale c vp)) (polyMul V vp)

def polyCompHomog (P U V : List ℤ) (deg : ℕ) : List ℤ :=
  match (polyPad P (deg + 1)).reverse with
  | [] => []
  | c :: rest => compHomogStep U V rest [c] V

def mulLin (a b : ℤ) (prev : ℤ) : List ℤ → List ℤ
  | [] => [prev]
  | x :: xs => (a * x + prev) :: mulLin a b (b * x) xs

def bernsteinStep (a b d : ℤ) : List ℤ → List ℤ → List ℤ → List ℤ
  | [], acc, _ => acc
  | c :: rest, acc, pw =>
    let acc' := polyAdd (mulLin a b 0 acc) (pw.map (c * ·))
    let pw' := mulLin d d 0 pw
    bernsteinStep a b d rest acc' pw'

def bernsteinFast (p : List ℤ) (a b d : ℤ) : List ℤ :=
  match p.reverse with
  | [] => []
  | c :: rest => bernsteinStep a b d rest [c] [d, d]

def shiftRayStep (a d : ℤ) : List ℤ → List ℤ → ℤ → List ℤ
  | [], acc, _ => acc
  | c :: rest, acc, dp =>
    shiftRayStep a d rest (polyAdd (mulLin a 1 0 acc) [c * dp]) (d * dp)

def shiftRayFast (p : List ℤ) (a d : ℤ) : List ℤ :=
  match p.reverse with
  | [] => []
  | c :: rest => shiftRayStep a d rest [c] d

/-! #### Correctness Proofs for Polynomial Arithmetic & Composition -/

@[simp] lemma evalPoly_nil (x : ℝ) : evalPoly [] x = 0 := rfl
@[simp] lemma evalPoly_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly (c :: p) x = (c : ℝ) + x * evalPoly p x := rfl

lemma evalPoly_polyAdd (p q : List ℤ) (x : ℝ) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q => simp only [polyAdd, evalPoly_cons, ih, Int.cast_add]; ring

lemma evalPoly_map_neg (q : List ℤ) (x : ℝ) :
    evalPoly (q.map (-·)) x = -evalPoly q x := by
  induction q with
  | nil => simp
  | cons a q ih => simp only [List.map_cons, evalPoly_cons, ih, Int.cast_neg]; ring

lemma evalPoly_polySub (p q : List ℤ) (x : ℝ) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  unfold polySub
  rw [evalPoly_polyAdd, evalPoly_map_neg]
  ring

lemma evalPoly_map_mul (k : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly (p.map (k * ·)) x = (k : ℝ) * evalPoly p x := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.map_cons, evalPoly_cons, ih, Int.cast_mul]; ring

lemma evalPoly_polyScale (k : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly (polyScale k p) x = (k : ℝ) * evalPoly p x := by
  unfold polyScale
  by_cases hk : k = 0
  · subst hk; simp
  · have hbeq : (k == 0) = false := beq_false_of_ne hk
    rw [hbeq]; simp [evalPoly_map_mul]

lemma evalPoly_polyMul (p q : List ℤ) (x : ℝ) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul]
  | cons a p ih =>
    simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly_cons, ih, Int.cast_zero,
      zero_add]
    ring

lemma evalPoly_polyTrim (p : List ℤ) (x : ℝ) :
    evalPoly (polyTrim p) x = evalPoly p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim]
    cases h : polyTrim p with
    | nil =>
      rw [h] at ih
      simp only [evalPoly_nil] at ih
      by_cases ha : a = 0
      · subst ha; simp [← ih]
      · have hbeq : (a == 0) = false := beq_false_of_ne ha
        simp [hbeq, ← ih]
    | cons b q =>
      rw [h] at ih
      simp only [evalPoly_cons, ih]

lemma evalPoly_of_polyEq {p q : List ℤ} (h : polyEq p q = true) (x : ℝ) :
    evalPoly p x = evalPoly q x := by
  unfold polyEq at h
  have hEq : polyTrim p = polyTrim q := beq_iff_eq.mp h
  rw [← evalPoly_polyTrim p x, hEq, evalPoly_polyTrim q x]

lemma evalPoly_ne_zero_of_neg {p q : List ℤ} {x : ℝ}
    (h : polyEq q (p.map (-·)) = true) (hq : evalPoly q x ≠ 0) :
    evalPoly p x ≠ 0 := by
  have h1 := evalPoly_of_polyEq h x
  rw [evalPoly_map_neg] at h1
  intro hp; apply hq; rw [h1, hp, neg_zero]

lemma evalPoly_append (p q : List ℤ) (x : ℝ) :
    evalPoly (p ++ q) x = evalPoly p x + x ^ p.length * evalPoly q x := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append, evalPoly_cons, ih, List.length_cons, pow_succ']; ring

lemma evalPoly_replicate_zero (n : ℕ) (x : ℝ) :
    evalPoly (List.replicate n (0 : ℤ)) x = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

lemma evalPoly_polyPad (p : List ℤ) (n : ℕ) (x : ℝ) :
    evalPoly (polyPad p n) x = evalPoly p x := by
  unfold polyPad
  rw [evalPoly_append, evalPoly_replicate_zero, mul_zero, add_zero]

/-- Reversed Horner accumulator matching `evalPoly`. -/
def hornerRev : List ℤ → ℝ → ℝ → ℝ
  | [], _, acc => acc
  | c :: rest, w, acc => hornerRev rest w ((c : ℝ) + w * acc)

lemma hornerRev_append (l₁ l₂ : List ℤ) (w acc : ℝ) :
    hornerRev (l₁ ++ l₂) w acc = hornerRev l₂ w (hornerRev l₁ w acc) := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons c rest ih => exact ih _

lemma hornerRev_reverse (p : List ℤ) (w : ℝ) :
    hornerRev p.reverse w 0 = evalPoly p w := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    rw [List.reverse_cons, hornerRev_append, ih]
    rfl

lemma evalPoly_compHomogStep (U V : List ℤ) (x : ℝ) (hV : evalPoly V x ≠ 0)
    (rest acc vp : List ℤ) (k : ℕ) (A : ℝ)
    (hacc : evalPoly acc x = evalPoly V x ^ k * A)
    (hvp : evalPoly vp x = evalPoly V x ^ (k + 1)) :
    evalPoly (compHomogStep U V rest acc vp) x =
      evalPoly V x ^ (k + rest.length) * hornerRev rest (evalPoly U x / evalPoly V x) A := by
  induction rest generalizing acc vp k A with
  | nil => simp [compHomogStep, hornerRev, hacc]
  | cons c rest ih =>
    simp only [compHomogStep, hornerRev, List.length_cons]
    have hacc' : evalPoly (polyAdd (polyMul U acc) (polyScale c vp)) x =
        evalPoly V x ^ (k + 1) * ((c : ℝ) + evalPoly U x / evalPoly V x * A) := by
      rw [evalPoly_polyAdd, evalPoly_polyMul, evalPoly_polyScale, hacc, hvp]
      field_simp [hV]; ring
    have hvp' : evalPoly (polyMul V vp) x = evalPoly V x ^ (k + 1 + 1) := by
      rw [evalPoly_polyMul, hvp]; ring
    have hres := ih _ _ (k + 1) _ hacc' hvp'
    simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hres

lemma evalPoly_polyCompHomog (P U V : List ℤ) (deg : ℕ) (x : ℝ)
    (hPdeg : P.length ≤ deg + 1) (hV : evalPoly V x ≠ 0) :
    evalPoly (polyCompHomog P U V deg) x =
      evalPoly V x ^ deg * evalPoly P (evalPoly U x / evalPoly V x) := by
  unfold polyCompHomog
  have hlen : (polyPad P (deg + 1)).length = deg + 1 := by
    unfold polyPad; simp; omega
  have hrev_len : (polyPad P (deg + 1)).reverse.length = deg + 1 := by
    rw [List.length_reverse, hlen]
  cases hrev : (polyPad P (deg + 1)).reverse with
  | nil => rw [hrev] at hrev_len; simp at hrev_len
  | cons c rest =>
    rw [hrev] at hrev_len
    have hrest_len : rest.length = deg := by simp at hrev_len; omega
    have hstep := evalPoly_compHomogStep U V x hV rest [c] V 0 (c : ℝ)
      (by simp) (by simp)
    rw [zero_add, hrest_len] at hstep
    rw [hstep]
    congr 1
    have hr := hornerRev_reverse (polyPad P (deg + 1)) (evalPoly U x / evalPoly V x)
    rw [hrev, hornerRev, mul_zero, add_zero, evalPoly_polyPad] at hr
    exact hr

/-! #### Correctness Proofs for Homogeneous Bernstein & Shifted-Ray Certificates -/

lemma length_mulLin (a b prev : ℤ) (xs : List ℤ) :
    (mulLin a b prev xs).length = xs.length + 1 := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [mulLin, ih]

lemma length_polyAdd_eq {p q : List ℤ} (h : p.length = q.length) :
    (polyAdd p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q => simp only [polyAdd, List.length_cons] at h ⊢; rw [ih (Nat.succ.inj h)]

lemma evalHomog_polyAdd {p q : List ℤ} (h : p.length = q.length) (u v : ℝ) :
    evalHomog (polyAdd p q) u v = evalHomog p u v + evalHomog q u v := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [polyAdd, evalHomog]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      have hpq : p.length = q.length := Nat.succ.inj h
      simp only [polyAdd, evalHomog, length_polyAdd_eq hpq, ih hpq, hpq, Int.cast_add]
      ring

lemma evalHomog_map_mul (c : ℤ) (p : List ℤ) (u v : ℝ) :
    evalHomog (p.map (c * ·)) u v = (c : ℝ) * evalHomog p u v := by
  induction p with
  | nil => simp [evalHomog]
  | cons a p ih => simp only [List.map_cons, evalHomog, List.length_map, ih, Int.cast_mul]; ring

lemma evalHomog_mulLin (a b prev : ℤ) (xs : List ℤ) (u v : ℝ) :
    evalHomog (mulLin a b prev xs) u v =
      (prev : ℝ) * v ^ xs.length + ((a : ℝ) * v + (b : ℝ) * u) * evalHomog xs u v := by
  induction xs generalizing prev with
  | nil => simp [mulLin, evalHomog]
  | cons x xs ih =>
    simp only [mulLin, evalHomog, length_mulLin, ih, List.length_cons, pow_succ', Int.cast_add,
      Int.cast_mul]
    ring

lemma evalPoly_mulLin (a b prev : ℤ) (xs : List ℤ) (t : ℝ) :
    evalPoly (mulLin a b prev xs) t =
      (prev : ℝ) + ((a : ℝ) + (b : ℝ) * t) * evalPoly xs t := by
  induction xs generalizing prev with
  | nil => simp [mulLin]
  | cons x xs ih =>
    simp only [mulLin, evalPoly_cons, ih, Int.cast_add, Int.cast_mul]
    ring

lemma evalHomog_bernsteinStep (a b d : ℤ) (x : ℝ)
    (rest acc pw : List ℤ) (k : ℕ) (A : ℝ)
    (hlen_acc : acc.length = k + 1) (hlen_pw : pw.length = k + 2)
    (hacc : evalHomog acc ((d : ℝ) * x - (a : ℝ)) ((b : ℝ) - (d : ℝ) * x) =
      ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ k * A)
    (hpw : evalHomog pw ((d : ℝ) * x - (a : ℝ)) ((b : ℝ) - (d : ℝ) * x) =
      ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (k + 1)) :
    evalHomog (bernsteinStep a b d rest acc pw) ((d : ℝ) * x - (a : ℝ)) ((b : ℝ) - (d : ℝ) * x) =
      ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (k + rest.length) * hornerRev rest x A := by
  set u := (d : ℝ) * x - (a : ℝ)
  set v := (b : ℝ) - (d : ℝ) * x
  set M := (d : ℝ) * ((b : ℝ) - (a : ℝ))
  have hlin_ab : (a : ℝ) * v + (b : ℝ) * u = M * x := by dsimp [u, v, M]; ring
  have hlin_dd : (d : ℝ) * v + (d : ℝ) * u = M := by dsimp [u, v, M]; ring
  induction rest generalizing acc pw k A with
  | nil => simp [bernsteinStep, hornerRev, hacc]
  | cons c rest ih =>
    simp only [bernsteinStep, hornerRev, List.length_cons]
    have hl1 : (mulLin a b 0 acc).length = (pw.map (c * ·)).length := by
      rw [length_mulLin, List.length_map, hlen_acc, hlen_pw]
    have hl_acc' : (polyAdd (mulLin a b 0 acc) (pw.map (c * ·))).length = k + 1 + 1 := by
      rw [length_polyAdd_eq hl1, length_mulLin, hlen_acc]
    have hl_pw' : (mulLin d d 0 pw).length = k + 1 + 2 := by
      rw [length_mulLin, hlen_pw]
    have hacc' : evalHomog (polyAdd (mulLin a b 0 acc) (pw.map (c * ·))) u v =
        M ^ (k + 1) * ((c : ℝ) + x * A) := by
      rw [evalHomog_polyAdd hl1, evalHomog_mulLin, evalHomog_map_mul, hlin_ab, hacc, hpw]
      simp only [Int.cast_zero, zero_mul, zero_add, pow_succ']; ring
    have hpw' : evalHomog (mulLin d d 0 pw) u v = M ^ (k + 1 + 1) := by
      rw [evalHomog_mulLin, hlin_dd, hpw]
      simp only [Int.cast_zero, zero_mul, zero_add, pow_succ']
    have hres := ih _ _ (k + 1) _ hl_acc' hl_pw' hacc' hpw'
    simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hres

lemma evalHomog_bernsteinFast {p : List ℤ} (hp : p ≠ []) (a b d : ℤ) (x : ℝ) :
    evalHomog (bernsteinFast p a b d) ((d : ℝ) * x - (a : ℝ)) ((b : ℝ) - (d : ℝ) * x) =
      ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (p.length - 1) * evalPoly p x := by
  unfold bernsteinFast
  cases hrev : p.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hp
  | cons c rest =>
    have hlen : rest.length = p.length - 1 := by
      have h1 := congr_arg List.length hrev
      simp at h1; omega
    have hstep := evalHomog_bernsteinStep a b d x rest [c] [d, d] 0 (c : ℝ)
      rfl rfl (by simp [evalHomog])
      (by simp [evalHomog]; ring)
    rw [zero_add, hlen] at hstep
    rw [hstep]
    congr 1
    have hr := hornerRev_reverse p x
    rw [hrev, hornerRev, mul_zero, add_zero] at hr
    exact hr

lemma evalPoly_shiftRayStep (a d : ℤ) (x : ℝ)
    (rest acc : List ℤ) (dp : ℤ) (k : ℕ) (A : ℝ)
    (hacc : evalPoly acc ((d : ℝ) * x - (a : ℝ)) = (d : ℝ) ^ k * A)
    (hdp : (dp : ℝ) = (d : ℝ) ^ (k + 1)) :
    evalPoly (shiftRayStep a d rest acc dp) ((d : ℝ) * x - (a : ℝ)) =
      (d : ℝ) ^ (k + rest.length) * hornerRev rest x A := by
  set t := (d : ℝ) * x - (a : ℝ)
  have hat : (a : ℝ) + (1 : ℤ) * t = (d : ℝ) * x := by dsimp [t]; push_cast; ring
  induction rest generalizing acc dp k A with
  | nil => simp [shiftRayStep, hornerRev, hacc]
  | cons c rest ih =>
    simp only [shiftRayStep, hornerRev, List.length_cons]
    have hacc' : evalPoly (polyAdd (mulLin a 1 0 acc) [c * dp]) t =
        (d : ℝ) ^ (k + 1) * ((c : ℝ) + x * A) := by
      rw [evalPoly_polyAdd, evalPoly_mulLin, hat, hacc]
      simp only [evalPoly_cons, evalPoly_nil, mul_zero, add_zero, Int.cast_zero, zero_add,
        Int.cast_mul, hdp, pow_succ']
      ring
    have hdp' : ((d * dp : ℤ) : ℝ) = (d : ℝ) ^ (k + 1 + 1) := by
      rw [Int.cast_mul, hdp]; ring
    have hres := ih _ _ (k + 1) _ hdp' hacc'
    simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hres

lemma evalPoly_shiftRayFast {p : List ℤ} (hp : p ≠ []) (a d : ℤ) (x : ℝ) :
    evalPoly (shiftRayFast p a d) ((d : ℝ) * x - (a : ℝ)) =
      (d : ℝ) ^ (p.length - 1) * evalPoly p x := by
  unfold shiftRayFast
  cases hrev : p.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hp
  | cons c rest =>
    have hlen : rest.length = p.length - 1 := by
      have h1 := congr_arg List.length hrev
      simp at h1; omega
    have hstep := evalPoly_shiftRayStep a d x rest [c] d 0 (c : ℝ)
      (by simp) (by simp)
    rw [zero_add, hlen] at hstep
    rw [hstep]
    congr 1
    have hr := hornerRev_reverse p x
    rw [hrev, hornerRev, mul_zero, add_zero] at hr
    exact hr

/-! #### Positivity Theorems for `evalHomog` and `evalPoly` -/

lemma evalHomog_nonneg {bs : List ℤ} {u v : ℝ}
    (hall : bs.all (fun c => decide (0 ≤ c)) = true) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ evalHomog bs u v := by
  induction bs with
  | nil => simp [evalHomog]
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [evalHomog]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hall.1
    have hr : 0 ≤ evalHomog rest u v := ih hall.2
    positivity

lemma evalHomog_pos_of_last {bs : List ℤ} {u v : ℝ}
    (hne : bs ≠ []) (hall : bs.all (fun c => decide (0 ≤ c)) = true)
    (hlast : 0 < bs.getLast!) (hu : 0 < u) (hv : 0 ≤ v) :
    0 < evalHomog bs u v := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    cases rest with
    | nil =>
      have hc_pos : (0 : ℤ) < c := by simpa [List.getLast!] using hlast
      simp only [evalHomog, List.length_nil, pow_zero, mul_one, mul_zero, add_zero]
      exact_mod_cast hc_pos
    | cons d rest' =>
      have hlast' : 0 < (d :: rest').getLast! := by simpa [List.getLast!] using hlast
      have hr : 0 < evalHomog (d :: rest') u v := ih (by simp) hall.2 hlast'
      rw [evalHomog]
      have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hall.1
      have h1 : 0 ≤ (c : ℝ) * v ^ (d :: rest').length := by positivity
      have h2 : 0 < u * evalHomog (d :: rest') u v := mul_pos hu hr
      linarith

lemma evalHomog_pos_of_head_last {bs : List ℤ} {u v : ℝ}
    (hne : bs ≠ []) (hall : bs.all (fun c => decide (0 ≤ c)) = true)
    (hhead : 0 < bs.head!) (hlast : 0 < bs.getLast!)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : 0 < u + v) :
    0 < evalHomog bs u v := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · cases bs with
    | nil => exact absurd rfl hne
    | cons c rest =>
      simp only [List.head!_cons] at hhead
      simp only [evalHomog, zero_mul, add_zero]
      have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hhead
      have hv_pos : 0 < v := by linarith
      positivity
  · exact evalHomog_pos_of_last hne hall hlast hu_pos hv

lemma evalPoly_nonneg {cs : List ℤ} {t : ℝ}
    (hall : cs.all (fun c => decide (0 ≤ c)) = true) (ht : 0 ≤ t) :
    0 ≤ evalPoly cs t := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [evalPoly_cons]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hall.1
    have hr := ih hall.2
    positivity

lemma evalPoly_pos_of_head {cs : List ℤ} {t : ℝ}
    (hne : cs ≠ []) (hall : cs.all (fun c => decide (0 ≤ c)) = true)
    (hhead : 0 < cs.head!) (ht : 0 ≤ t) :
    0 < evalPoly cs t := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c rest =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.head!_cons] at hhead
    simp only [evalPoly_cons]
    have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hhead
    have hr : 0 ≤ evalPoly rest t := evalPoly_nonneg hall.2 ht
    nlinarith

lemma evalPoly_pos_of_any {cs : List ℤ} {t : ℝ}
    (hall : cs.all (fun c => decide (0 ≤ c)) = true)
    (hany : cs.any (fun c => decide (0 < c)) = true) (ht : 0 < t) :
    0 < evalPoly cs t := by
  induction cs with
  | nil => simp at hany
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hany
    simp only [evalPoly_cons]
    rcases hany with hc_pos | hrest_any
    · have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      have hr : 0 ≤ evalPoly rest t := evalPoly_nonneg hall.2 (le_of_lt ht)
      nlinarith
    · have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hall.1
      have hr : 0 < evalPoly rest t := ih hall.2 hrest_any
      nlinarith

lemma evalPoly_pos_on_Icc {p : List ℤ} {a b d : ℤ} {x : ℝ}
    (hp : p ≠ [])
    (hbs_ne : bernsteinFast p a b d ≠ [])
    (hall : (bernsteinFast p a b d).all (fun c => decide (0 ≤ c)) = true)
    (hhead : 0 < (bernsteinFast p a b d).head!)
    (hlast : 0 < (bernsteinFast p a b d).getLast!)
    (hd : (0 : ℝ) < (d : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (hlo : (a : ℝ) ≤ (d : ℝ) * x) (hhi : (d : ℝ) * x ≤ (b : ℝ)) :
    0 < evalPoly p x := by
  have hEq := evalHomog_bernsteinFast hp a b d x
  have hu : 0 ≤ (d : ℝ) * x - (a : ℝ) := by linarith
  have hv : 0 ≤ (b : ℝ) - (d : ℝ) * x := by linarith
  have hsum : 0 < ((d : ℝ) * x - (a : ℝ)) + ((b : ℝ) - (d : ℝ) * x) := by linarith
  have hpos := evalHomog_pos_of_head_last hbs_ne hall hhead hlast hu hv hsum
  rw [hEq] at hpos
  have hM : 0 < ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (p.length - 1) := by
    have : 0 < (d : ℝ) * ((b : ℝ) - (a : ℝ)) := mul_pos hd (by linarith)
    positivity
  exact pos_of_mul_pos_right hpos (le_of_lt hM)

lemma evalPoly_pos_on_Ioc {p : List ℤ} {a b d : ℤ} {x : ℝ}
    (hp : p ≠ [])
    (hbs_ne : bernsteinFast p a b d ≠ [])
    (hall : (bernsteinFast p a b d).all (fun c => decide (0 ≤ c)) = true)
    (hlast : 0 < (bernsteinFast p a b d).getLast!)
    (hd : (0 : ℝ) < (d : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (hlo : (a : ℝ) < (d : ℝ) * x) (hhi : (d : ℝ) * x ≤ (b : ℝ)) :
    0 < evalPoly p x := by
  have hEq := evalHomog_bernsteinFast hp a b d x
  have hu : 0 < (d : ℝ) * x - (a : ℝ) := by linarith
  have hv : 0 ≤ (b : ℝ) - (d : ℝ) * x := by linarith
  have hpos := evalHomog_pos_of_last hbs_ne hall hlast hu hv
  rw [hEq] at hpos
  have hM : 0 < ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (p.length - 1) := by
    have : 0 < (d : ℝ) * ((b : ℝ) - (a : ℝ)) := mul_pos hd (by linarith)
    positivity
  exact pos_of_mul_pos_right hpos (le_of_lt hM)

lemma evalPoly_pos_on_Ici {p : List ℤ} {a d : ℤ} {x : ℝ}
    (hp : p ≠ [])
    (hcs_ne : shiftRayFast p a d ≠ [])
    (hall : (shiftRayFast p a d).all (fun c => decide (0 ≤ c)) = true)
    (hhead : 0 < (shiftRayFast p a d).head!)
    (hd : (0 : ℝ) < (d : ℝ)) (hlo : (a : ℝ) ≤ (d : ℝ) * x) :
    0 < evalPoly p x := by
  have hEq := evalPoly_shiftRayFast hp a d x
  have hpos := evalPoly_pos_of_head (t := (d : ℝ) * x - (a : ℝ)) hcs_ne hall hhead (by linarith)
  rw [hEq] at hpos
  have hM : 0 < (d : ℝ) ^ (p.length - 1) := by positivity
  exact pos_of_mul_pos_right hpos (le_of_lt hM)

lemma evalPoly_pos_on_Ioi {p : List ℤ} {a d : ℤ} {x : ℝ}
    (hp : p ≠ [])
    (hall : (shiftRayFast p a d).all (fun c => decide (0 ≤ c)) = true)
    (hany : (shiftRayFast p a d).any (fun c => decide (0 < c)) = true)
    (hd : (0 : ℝ) < (d : ℝ)) (hlo : (a : ℝ) < (d : ℝ) * x) :
    0 < evalPoly p x := by
  have hEq := evalPoly_shiftRayFast hp a d x
  have hpos := evalPoly_pos_of_any (t := (d : ℝ) * x - (a : ℝ)) hall hany (by linarith)
  rw [hEq] at hpos
  have hM : 0 < (d : ℝ) ^ (p.length - 1) := by positivity
  exact pos_of_mul_pos_right hpos (le_of_lt hM)

/-! #### Certified Rational-Function Arithmetic & Composition Combinators -/

lemma rat_add_eq {N₁ D₁ N₂ D₂ N D G : List ℤ} {x : ℝ}
    (hD1 : evalPoly D₁ x ≠ 0) (hD2 : evalPoly D₂ x ≠ 0) (hD : evalPoly D x ≠ 0)
    (hN : polyEq (polyMul G N) (polyAdd (polyMul N₁ D₂) (polyMul N₂ D₁)) = true)
    (hDen : polyEq (polyMul G D) (polyMul D₁ D₂) = true) :
    evalPoly N₁ x / evalPoly D₁ x + evalPoly N₂ x / evalPoly D₂ x = evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polyAdd, evalPoly_polyMul, evalPoly_polyMul] at h1
  rw [evalPoly_polyMul, evalPoly_polyMul] at h2
  field_simp [hD1, hD2, hD]
  linear_combination -(evalPoly D x * h1) + evalPoly N x * h2

lemma rat_sub_eq {N₁ D₁ N₂ D₂ N D G : List ℤ} {x : ℝ}
    (hD1 : evalPoly D₁ x ≠ 0) (hD2 : evalPoly D₂ x ≠ 0) (hD : evalPoly D x ≠ 0)
    (hN : polyEq (polyMul G N) (polySub (polyMul N₁ D₂) (polyMul N₂ D₁)) = true)
    (hDen : polyEq (polyMul G D) (polyMul D₁ D₂) = true) :
    evalPoly N₁ x / evalPoly D₁ x - evalPoly N₂ x / evalPoly D₂ x = evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polySub, evalPoly_polyMul, evalPoly_polyMul] at h1
  rw [evalPoly_polyMul, evalPoly_polyMul] at h2
  field_simp [hD1, hD2, hD]
  linear_combination -(evalPoly D x * h1) + evalPoly N x * h2

lemma rat_mul_eq {N₁ D₁ N₂ D₂ N D G : List ℤ} {x : ℝ}
    (hD1 : evalPoly D₁ x ≠ 0) (hD2 : evalPoly D₂ x ≠ 0) (hD : evalPoly D x ≠ 0)
    (hN : polyEq (polyMul G N) (polyMul N₁ N₂) = true)
    (hDen : polyEq (polyMul G D) (polyMul D₁ D₂) = true) :
    evalPoly N₁ x / evalPoly D₁ x * (evalPoly N₂ x / evalPoly D₂ x) = evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polyMul] at h1 h2
  field_simp [hD1, hD2, hD]
  linear_combination -(evalPoly D x * h1) + evalPoly N x * h2

lemma rat_div_eq {N₁ D₁ N₂ D₂ N D G : List ℤ} {x : ℝ}
    (hD1 : evalPoly D₁ x ≠ 0) (_hD2 : evalPoly D₂ x ≠ 0) (hN2 : evalPoly N₂ x ≠ 0) (hD : evalPoly D x ≠ 0)
    (hN : polyEq (polyMul G N) (polyMul N₁ D₂) = true)
    (hDen : polyEq (polyMul G D) (polyMul D₁ N₂) = true) :
    (evalPoly N₁ x / evalPoly D₁ x) / (evalPoly N₂ x / evalPoly D₂ x) = evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polyMul] at h1 h2
  field_simp [hD1, hN2, hD]
  linear_combination -(evalPoly D x * h1) + evalPoly N x * h2

lemma rat_comp_eq {F : ℝ → ℝ} {P Q U V N D G : List ℤ} {deg : ℕ} {x : ℝ}
    (hF : ∀ z : ℝ, evalPoly Q z ≠ 0 → F z = evalPoly P z / evalPoly Q z)
    (hV : evalPoly V x ≠ 0) (hD : evalPoly D x ≠ 0) (hG : evalPoly G x ≠ 0)
    (hPdeg : P.length ≤ deg + 1) (hQdeg : Q.length ≤ deg + 1)
    (hN : polyEq (polyMul G N) (polyCompHomog P U V deg) = true)
    (hDen : polyEq (polyMul G D) (polyCompHomog Q U V deg) = true) :
    F (evalPoly U x / evalPoly V x) = evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polyCompHomog P U V deg x hPdeg hV] at h1
  rw [evalPoly_polyMul, evalPoly_polyCompHomog Q U V deg x hQdeg hV] at h2
  have hVpow : evalPoly V x ^ deg ≠ 0 := pow_ne_zero deg hV
  have hQne : evalPoly Q (evalPoly U x / evalPoly V x) ≠ 0 := by
    intro h0
    have : evalPoly G x * evalPoly D x = 0 := by rw [h2, h0, mul_zero]
    exact mul_ne_zero hG hD this
  rw [hF _ hQne]
  field_simp [hQne, hD]
  have hmul : evalPoly G x * (evalPoly P (evalPoly U x / evalPoly V x) * evalPoly D x) =
      evalPoly G x * (evalPoly Q (evalPoly U x / evalPoly V x) * evalPoly N x) := by
    apply mul_left_cancel₀ hVpow
    linear_combination -(evalPoly D x * evalPoly G x * h1) + evalPoly N x * evalPoly G x * h2
  exact mul_left_cancel₀ hG hmul

/-! ### Section 2: Extension D Functions & Base Rational Template Identities -/

/-- `r(y) = y^2 / (1 + y)`. -/
noncomputable def rOfY (y : ℝ) : ℝ := y ^ 2 / (1 + y)

/-- `D(x) = x - log(1 + x)`. -/
noncomputable def D_fn (x : ℝ) : ℝ := x - Real.log (1 + x)

/-- Exact normalization `Z_k(x, t₀)` of the degree-`k` subharmonic radial surrogate. -/
noncomputable def Z_k (k : ℕ) (x t₀ : ℝ) : ℝ :=
  (1 + x) + Real.exp (-(t₀ / (1 + x))) *
    ((∑ j ∈ Finset.Icc 1 k, (k.factorial : ℝ) / (((k - j).factorial : ℝ) * t₀ ^ j)) - x)

/-- Exact closed-form Gaussian expectation `Φ_k(x; t₀)`. -/
noncomputable def Phi_k (k : ℕ) (x t₀ : ℝ) : ℝ :=
  -Real.log (Z_k k x t₀) + x * (1 - Real.exp (-(t₀ / (1 + x)))) + (k : ℝ) * E1 (t₀ / (1 + x))

/-- Per-block lower-bound gap `g_k(y; t₀) = Φ_k(ky; t₀) - D(ky) / (1 + r(y))`. -/
noncomputable def g_k (k : ℕ) (y t₀ : ℝ) : ℝ :=
  Phi_k k ((k : ℝ) * y) t₀ - D_fn ((k : ℝ) * y) / (1 + rOfY y)

/-- Anari–Rezaei universal per-block upper bound `(1/2) log(1 + r(y)^2)`. -/
noncomputable def rhs_target (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + rOfY y ^ 2)

/-- `C^1`-smooth cutoff `t₀^{smooth}(k, y) = (1 + ky) / y` (gives `s₀ = 1/y`, independent of `k`). -/
noncomputable def t0Smooth (k : ℕ) (y : ℝ) : ℝ := (1 + (k : ℝ) * y) / y

/-- Magic cutoff for `k = 2`: `t₀^{magic}(y) = 2 / (√(1 + 4y) - 1)` (gives `Z_2 ≡ 1 + 2y` identically). -/
noncomputable def t0Magic (y : ℝ) : ℝ := 2 / (Real.sqrt (1 + 4 * y) - 1)

/-- Unified cutoff `t₀^*(k, y)` across all `k ≥ 2`. -/
noncomputable def t0Opt (k : ℕ) (y : ℝ) : ℝ :=
  if k = 2 then t0Magic y else t0Smooth k y

/-- Uniform smooth lower bound `B_k(y)` for `k ≥ 4`. -/
noncomputable def B_k (k : ℝ) (y : ℝ) : ℝ :=
  k * (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) + E1 (1 / y)) -
    (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + k * y)

/-- Exact partial derivative `∂B_k / ∂k`. -/
noncomputable def dB_k (k : ℝ) (y : ℝ) : ℝ :=
  k * y ^ 4 / ((y ^ 2 + y + 1) * (1 + k * y)) - (y * Real.exp (-(1 / y)) - E1 (1 / y))

/-- Exact `k = 3` normalization defect `Δ₃(y) = 3 y^2 (27 y^2 + 10 y + 1) / (1 + 3 y)^4`. -/
noncomputable def Delta3 (y : ℝ) : ℝ :=
  3 * y ^ 2 * (27 * y ^ 2 + 10 * y + 1) / (1 + 3 * y) ^ 4

/-- Algebraic `k = 2` coordinate `v = √(1 + 4y) ∈ (1, ∞)` helpers. -/
noncomputable def yOfV (v : ℝ) : ℝ := (v ^ 2 - 1) / 4
noncomputable def rrOfV (v : ℝ) : ℝ := (v ^ 2 - 1) ^ 2 / (v ^ 4 + 2 * v ^ 2 + 13)
noncomputable def s0OfV (v : ℝ) : ℝ := 4 / ((v - 1) * (v ^ 2 + 1))
noncomputable def d2OfV (v : ℝ) : ℝ := 1 - 16 * (1 + rOfY (yOfV v) ^ 2) / (v ^ 2 + 1) ^ 2

/-- Rational helper functions for the 31 certificates. -/
noncomputable def expNegUb6Fn (s : ℝ) : ℝ := expNegUb 6 s
noncomputable def expNegUb8Fn (s : ℝ) : ℝ := expNegUb 8 s
noncomputable def expNegUb10Fn (s : ℝ) : ℝ := expNegUb 10 s
noncomputable def yeSmall2Fn (s : ℝ) : ℝ := (1 - s + s ^ 2 / 2) / s + 5773 / 10000 - s + s ^ 2 / 4
noncomputable def yeSmall4Fn (s : ℝ) : ℝ :=
  (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) / s +
    5773 / 10000 - s + s ^ 2 / 4 - s ^ 3 / 18 + s ^ 4 / 96
noncomputable def expHalf2Fn (s : ℝ) : ℝ := (1 - s / 2 + s ^ 2 / 8 - s ^ 3 / 48) ^ 2
noncomputable def expOdd3Fn (s : ℝ) : ℝ := 1 - s + s ^ 2 / 2 - s ^ 3 / 6
noncomputable def expEven2Fn (s : ℝ) : ℝ := 1 - s + s ^ 2 / 2
noncomputable def expEven4Fn (s : ℝ) : ℝ := 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24
noncomputable def e1Small2Fn (s : ℝ) : ℝ := -(5773 / 10000) + s - s ^ 2 / 4
noncomputable def e1Small4Fn (s : ℝ) : ℝ := -(5773 / 10000) + s - s ^ 2 / 4 + s ^ 3 / 18 - s ^ 4 / 96

/-! #### Base Template Identities `fn z = evalPoly P z / evalPoly Q z` -/

private lemma logUb2_rat_eq (z : ℝ) (hQ : evalPoly [240, 600, 540, 210, 30] z ≠ 0) :
    logUb2 z = evalPoly [0, 240, 480, 320, 80, 3] z / evalPoly [240, 600, 540, 210, 30] z := by
  simp only [evalPoly, Int.cast_ofNat, Int.cast_zero] at hQ ⊢
  have hQ' : 30 * (1 + z) * (2 + z) ^ 3 ≠ 0 := by intro h; apply hQ; linear_combination h
  have h1 : (1 + z : ℝ) ≠ 0 := by intro h; apply hQ'; rw [h]; ring
  have h2 : (2 + z : ℝ) ≠ 0 := by intro h; apply hQ'; rw [h]; ring
  have h3 : 1 - (z / (2 + z)) ^ 2 = 4 * (1 + z) / (2 + z) ^ 2 := by field_simp [h2]; ring
  unfold logUb2; dsimp only; rw [h3]; field_simp [h1, h2]; ring

private lemma logLb2_rat_eq (z : ℝ) (hQ : evalPoly [24, 36, 18, 3] z ≠ 0) :
    logLb2 z = evalPoly [0, 24, 24, 8] z / evalPoly [24, 36, 18, 3] z := by
  simp only [evalPoly, Int.cast_ofNat, Int.cast_zero] at hQ ⊢
  have hQ' : 3 * (2 + z) ^ 3 ≠ 0 := by intro h; apply hQ; linear_combination h
  have h2 : (2 + z : ℝ) ≠ 0 := by intro h; apply hQ'; rw [h]; ring
  unfold logLb2; field_simp [h2]; ring

private lemma logLb3_rat_eq (z : ℝ) (hQ : evalPoly [480, 1200, 1200, 600, 150, 15] z ≠ 0) :
    logLb3 z = evalPoly [0, 480, 960, 760, 280, 46] z / evalPoly [480, 1200, 1200, 600, 150, 15] z := by
  simp only [evalPoly, Int.cast_ofNat, Int.cast_zero] at hQ ⊢
  have hQ' : 15 * (2 + z) ^ 5 ≠ 0 := by intro h; apply hQ; linear_combination h
  have h2 : (2 + z : ℝ) ≠ 0 := by intro h; apply hQ'; rw [h]; ring
  unfold logLb3; field_simp [h2]; ring

private lemma padeR3_rat_eq (z : ℝ) (_hQ : evalPoly [6, 18, 9, 1] z ≠ 0) :
    padeR3 z = evalPoly [11, 8, 1] z / evalPoly [6, 18, 9, 1] z := by
  unfold padeR3; simp [evalPoly]; congr 1 <;> ring

private lemma padeR4_rat_eq (z : ℝ) (_hQ : evalPoly [24, 96, 72, 16, 1] z ≠ 0) :
    padeR4 z = evalPoly [50, 58, 15, 1] z / evalPoly [24, 96, 72, 16, 1] z := by
  unfold padeR4; simp [evalPoly]; congr 1 <;> ring

private lemma padeR5_rat_eq (z : ℝ) (_hQ : evalPoly [120, 600, 600, 200, 25, 1] z ≠ 0) :
    padeR5 z = evalPoly [274, 444, 177, 24, 1] z / evalPoly [120, 600, 600, 200, 25, 1] z := by
  unfold padeR5; simp [evalPoly]; congr 1 <;> ring

private lemma expNegUb6_rat_eq (z : ℝ) (_hQ : evalPoly [720, 720, 360, 120, 30, 6, 1] z ≠ 0) :
    expNegUb6Fn z = evalPoly [720] z / evalPoly [720, 720, 360, 120, 30, 6, 1] z := by
  unfold expNegUb6Fn expNegUb
  have hrew : (∑ j ∈ Finset.range (6 + 1), z ^ j / (j.factorial : ℝ)) = evalPoly [720, 720, 360, 120, 30, 6, 1] z / 720 := by
    simp [Finset.sum_range_succ, evalPoly, Nat.factorial]; ring
  rw [hrew]; simp [evalPoly]

private lemma expNegUb8_rat_eq (z : ℝ) (_hQ : evalPoly [40320, 40320, 20160, 6720, 1680, 336, 56, 8, 1] z ≠ 0) :
    expNegUb8Fn z = evalPoly [40320] z / evalPoly [40320, 40320, 20160, 6720, 1680, 336, 56, 8, 1] z := by
  unfold expNegUb8Fn expNegUb
  have hrew : (∑ j ∈ Finset.range (8 + 1), z ^ j / (j.factorial : ℝ)) = evalPoly [40320, 40320, 20160, 6720, 1680, 336, 56, 8, 1] z / 40320 := by
    simp [Finset.sum_range_succ, evalPoly, Nat.factorial]; ring
  rw [hrew]; simp [evalPoly]

private lemma expNegUb10_rat_eq (z : ℝ) (_hQ : evalPoly [3628800, 3628800, 1814400, 604800, 151200, 30240, 5040, 720, 90, 10, 1] z ≠ 0) :
    expNegUb10Fn z = evalPoly [3628800] z / evalPoly [3628800, 3628800, 1814400, 604800, 151200, 30240, 5040, 720, 90, 10, 1] z := by
  unfold expNegUb10Fn expNegUb
  have hrew : (∑ j ∈ Finset.range (10 + 1), z ^ j / (j.factorial : ℝ)) = evalPoly [3628800, 3628800, 1814400, 604800, 151200, 30240, 5040, 720, 90, 10, 1] z / 3628800 := by
    simp [Finset.sum_range_succ, evalPoly, Nat.factorial]; ring
  rw [hrew]; simp [evalPoly]

private lemma yeSmall2_rat_eq (z : ℝ) (hQ : evalPoly [0, 10000] z ≠ 0) :
    yeSmall2Fn z = evalPoly [10000, -4227, -5000, 2500] z / evalPoly [0, 10000] z := by
  simp [evalPoly] at hQ ⊢
  unfold yeSmall2Fn; field_simp [hQ]; ring

private lemma yeSmall4_rat_eq (z : ℝ) (hQ : evalPoly [0, 180000] z ≠ 0) :
    yeSmall4Fn z = evalPoly [180000, -76086, -90000, 15000, -2500, 1875] z / evalPoly [0, 180000] z := by
  simp [evalPoly] at hQ ⊢
  unfold yeSmall4Fn; field_simp [hQ]; ring

private lemma expHalf2_rat_eq (z : ℝ) (_hQ : evalPoly [2304] z ≠ 0) :
    expHalf2Fn z = evalPoly [2304, -2304, 1152, -384, 84, -12, 1] z / evalPoly [2304] z := by
  unfold expHalf2Fn; simp [evalPoly]; ring

private lemma expOdd3_rat_eq (z : ℝ) (_hQ : evalPoly [6] z ≠ 0) :
    expOdd3Fn z = evalPoly [6, -6, 3, -1] z / evalPoly [6] z := by
  unfold expOdd3Fn; simp [evalPoly]; ring

private lemma expEven2_rat_eq (z : ℝ) (_hQ : evalPoly [2] z ≠ 0) :
    expEven2Fn z = evalPoly [2, -2, 1] z / evalPoly [2] z := by
  unfold expEven2Fn; simp [evalPoly]; ring

private lemma expEven4_rat_eq (z : ℝ) (_hQ : evalPoly [24] z ≠ 0) :
    expEven4Fn z = evalPoly [24, -24, 12, -4, 1] z / evalPoly [24] z := by
  unfold expEven4Fn; simp [evalPoly]; ring

private lemma e1Small2_rat_eq (z : ℝ) (_hQ : evalPoly [10000] z ≠ 0) :
    e1Small2Fn z = evalPoly [-5773, 10000, -2500] z / evalPoly [10000] z := by
  unfold e1Small2Fn; simp [evalPoly]; ring

private lemma e1Small4_rat_eq (z : ℝ) (_hQ : evalPoly [180000] z ≠ 0) :
    e1Small4Fn z = evalPoly [-103914, 180000, -45000, 10000, -1875] z / evalPoly [180000] z := by
  unfold e1Small4Fn; simp [evalPoly]; ring

/-! ### Section 3: All `31/31` Exact Rational Bernstein & Shifted-Ray Certificates -/

private def helper_2_hi_z3_N : List ℤ := [-1, -18, -90, 71, -180, -26622, -190242, -610092, -1251315, -2228472, -2186028, 408969, 3149496, 25771608, 18423288, 23383404]
private def helper_2_hi_z3_D : List ℤ := [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336, 12754584]
private lemma helper_2_hi_z3_eq {y : ℝ} (hy : 2 ≤ y) :
    (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) = evalPoly helper_2_hi_z3_N y / evalPoly helper_2_hi_z3_D y := by
  have s1_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s2_d : evalPoly [0, 0, 0, 6] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : expOdd3Fn ((1 / y)) = evalPoly [-1, 3, -6, 6] y / evalPoly [0, 0, 0, 6] y := by
    refine (congrArg expOdd3Fn s1).trans ?_
    exact rat_comp_eq (P := [6, -6, 3, -1]) (Q := [6]) (deg := 3) (G := [1])
      (hF := fun z hz => expOdd3_rat_eq z hz) (hV := s1_d) (hD := s2_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s3_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108, 81] y := by unfold Delta3; simp [evalPoly]; ring
  have s4_d : evalPoly [0, 2, 24, 108, 216, 162] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : (expOdd3Fn ((1 / y)) * (Delta3 y)) = evalPoly [-1, -7, -3, 27, -102, 162] y / evalPoly [0, 2, 24, 108, 216, 162] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s2 s3).trans ?_
    exact rat_mul_eq (G := [0, 0, 3]) (hD1 := s2_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s5 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s6_d : evalPoly [0, 0, 4, 96, 1008, 6048, 22680, 54432, 81648, 69984, 26244] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) = evalPoly [1, 14, 55, -12, -165, 942, -927, -6480, 19152, -33048, 26244] y / evalPoly [0, 0, 4, 96, 1008, 6048, 22680, 54432, 81648, 69984, 26244] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s4).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s4_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [0, 0, 8, 192, 2016, 12096, 45360, 108864, 163296, 139968, 52488] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y)))) = evalPoly [1, 14, 55, -12, -165, 942, -927, -6480, 19152, -33048, 26244] y / evalPoly [0, 0, 8, 192, 2016, 12096, 45360, 108864, 163296, 139968, 52488] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s5 s6).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s5_d) (hD2 := s6_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [0, 0, 8, 192, 2016, 12096, 45360, 108864, 163296, 139968, 52488] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : ((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) = evalPoly [1, 10, -21, -576, -2145, -2166, -2907, -10044, 18828, 3888, 78732] y / evalPoly [0, 0, 8, 192, 2016, 12096, 45360, 108864, 163296, 139968, 52488] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_add_eq (G := [0, 2, 24, 108, 216, 162]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [3] y ≠ 0 := by simp [evalPoly]
  have s9 : (1 / 3 : ℝ) = evalPoly [1] y / evalPoly [3] y := by simp [evalPoly]
  have s10_d : evalPoly [0, 0, 4, 96, 1008, 6048, 22680, 54432, 81648, 69984, 26244] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) = evalPoly [1, 14, 55, -12, -165, 942, -927, -6480, 19152, -33048, 26244] y / evalPoly [0, 0, 4, 96, 1008, 6048, 22680, 54432, 81648, 69984, 26244] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s4).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s4_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [0, 0, 0, 8, 288, 4752, 47520, 320760, 1539648, 5388768, 13856832, 25981560, 34642080, 31177872, 17006112, 4251528] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y))) = evalPoly [-1, -21, -156, -388, 360, 468, -8838, 15822, 69309, -229419, 219834, 943326, -3974292, 7182108, -8030664, 4251528] y / evalPoly [0, 0, 0, 8, 288, 4752, 47520, 320760, 1539648, 5388768, 13856832, 25981560, 34642080, 31177872, 17006112, 4251528] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s10 s4).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s10_d) (hD2 := s4_d) (hD := s11_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336, 12754584] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))) = evalPoly [-1, -21, -156, -388, 360, 468, -8838, 15822, 69309, -229419, 219834, 943326, -3974292, 7182108, -8030664, 4251528] y / evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336, 12754584] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s9 s11).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s9_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336, 12754584] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) = evalPoly [-1, -18, -90, 71, -180, -26622, -190242, -610092, -1251315, -2228472, -2186028, 408969, 3149496, 25771608, 18423288, 23383404] y / evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336, 12754584] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s8 s12).trans ?_
    exact rat_add_eq (G := [0, 0, 8, 192, 2016, 12096, 45360, 108864, 163296, 139968, 52488]) (hD1 := s8_d) (hD2 := s12_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s13

private def helper_g2_core4_N : List ℤ := [-8075291, 20991164, -52253988, 84900132, -114437952, 138495804, -140177732, 124787780, -101509134, 71584980, -45864972, 26938764, -13693752, 6337332, -2472588, 782604, -173151]
private def helper_g2_core4_D : List ℤ := [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000, 45000]
private lemma helper_g2_core4_eq {v : ℝ} (hv : 2 ≤ v) :
    ((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) = evalPoly helper_g2_core4_N v / evalPoly helper_g2_core4_D v := by
  have s1_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (rrOfV v) = evalPoly [1, 0, -2, 0, 1] v / evalPoly [13, 0, 2, 0, 1] v := by unfold rrOfV; simp [evalPoly]; ring
  have s3_d : evalPoly [26, 0, 4, 0, 2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : ((2 * yOfV v) * (rrOfV v)) = evalPoly [-1, 0, 3, 0, -3, 0, 1] v / evalPoly [26, 0, 4, 0, 2] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s2).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s2_d) (hD := s3_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s4 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s5_d : evalPoly [90000, -360000, 900000, -1800000, 2790000, -3600000, 3960000, -3600000, 2790000, -1800000, 900000, -360000, 90000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s5 : e1Small4Fn ((s0OfV v)) = evalPoly [-1331957, 2327828, -4079570, 6399140, -7010667, 7118280, -6246108, 4238280, -2690667, 1399140, -519570, 207828, -51957] v / evalPoly [90000, -360000, 900000, -1800000, 2790000, -3600000, 3960000, -3600000, 2790000, -1800000, 900000, -360000, 90000] v := by
    refine (congrArg e1Small4Fn s4).trans ?_
    exact rat_comp_eq (P := [-103914, 180000, -45000, 10000, -1875]) (Q := [180000]) (deg := 4) (G := [2])
      (hF := fun z hz => e1Small4_rat_eq z hz) (hV := s4_d) (hD := s5_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by unfold yOfV; simp [evalPoly]; ring
  have s7_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s7 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s8_d : evalPoly [3, -12, 30, -60, 93, -120, 132, -120, 93, -60, 30, -12, 3] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s8 : expEven4Fn ((s0OfV v)) = evalPoly [103, -128, 206, -308, 309, -312, 276, -192, 129, -72, 30, -12, 3] v / evalPoly [3, -12, 30, -60, 93, -120, 132, -120, 93, -60, 30, -12, 3] v := by
    refine (congrArg expEven4Fn s7).trans ?_
    exact rat_comp_eq (P := [24, -24, 12, -4, 1]) (Q := [24]) (deg := 4) (G := [8])
      (hF := fun z hz => expEven4_rat_eq z hz) (hV := s7_d) (hD := s8_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [-12, 36, -84, 156, -216, 264, -264, 216, -156, 84, -36, 12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s9 : ((yOfV v) * expEven4Fn ((s0OfV v))) = evalPoly [103, -25, 78, -102, 1, -3, -36, 84, -63, 57, -42, 18, -9, 3] v / evalPoly [-12, 36, -84, 156, -216, 264, -264, 216, -156, 84, -36, 12] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s6 s8).trans ?_
    exact rat_mul_eq (G := [-1, 1]) (hD1 := s6_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s10 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s11_d : evalPoly [90000, -360000, 900000, -1800000, 2790000, -3600000, 3960000, -3600000, 2790000, -1800000, 900000, -360000, 90000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s11 : (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))) = evalPoly [-559457, 1367828, -3307070, 5049140, -6238167, 7088280, -6493608, 5138280, -3793167, 2299140, -1262070, 657828, -254457, 90000, -22500] v / evalPoly [90000, -360000, 900000, -1800000, 2790000, -3600000, 3960000, -3600000, 2790000, -1800000, 900000, -360000, 90000] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s5 s9).trans ?_
    exact rat_sub_eq (G := [-12, 36, -84, 156, -216, 264, -264, 216, -156, 84, -36, 12]) (hD1 := s5_d) (hD2 := s9_d) (hD := s11_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [45000, -180000, 450000, -900000, 1395000, -1800000, 1980000, -1800000, 1395000, -900000, 450000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s12 : ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v))))) = evalPoly [-559457, 1367828, -3307070, 5049140, -6238167, 7088280, -6493608, 5138280, -3793167, 2299140, -1262070, 657828, -254457, 90000, -22500] v / evalPoly [45000, -180000, 450000, -900000, 1395000, -1800000, 1980000, -1800000, 1395000, -900000, 450000, -180000, 45000] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s10 s11).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s10_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : (2 - rrOfV v) = evalPoly [25, 0, 6, 0, 1] v / evalPoly [13, 0, 2, 0, 1] v := by
    unfold rrOfV; have hd : (v ^ 4 + 2 * v ^ 2 + 13 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [hd]; ring
  have s14_d : evalPoly [10000] v ≠ 0 := by simp [evalPoly]
  have s14 : (6932 / 10000 : ℝ) = evalPoly [6932] v / evalPoly [10000] v := by simp [evalPoly]
  have s15_d : evalPoly [32500, 0, 5000, 0, 2500] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s15 : ((2 - rrOfV v) * (6932 / 10000 : ℝ)) = evalPoly [43325, 0, 10398, 0, 1733] v / evalPoly [32500, 0, 5000, 0, 2500] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s13 s14).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s13_d) (hD2 := s14_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s16_d : evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s16 : (((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) = evalPoly [-7295441, 17871764, -44268324, 68554476, -88359768, 103433748, -99750308, 85483340, -68131554, 47253660, -30891852, 18828324, -10075248, 4964796, -1973484, 657828, -141957] v / evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s3 s12).trans ?_
    exact rat_add_eq (G := [2]) (hD1 := s3_d) (hD2 := s12_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s17 : ((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) = evalPoly [-8075291, 20991164, -52253988, 84900132, -114437952, 138495804, -140177732, 124787780, -101509134, 71584980, -45864972, 26938764, -13693752, 6337332, -2472588, 782604, -173151] v / evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000, 45000] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s16 s15).trans ?_
    exact rat_sub_eq (G := [32500, 0, 5000, 0, 2500]) (hD1 := s16_d) (hD2 := s15_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s17

private def helper_g2_base4_sharp_N : List ℤ := [-23790100069360687, 64546671461772748, -249811157229222106, 509350827984004684, -1136409729567329114, 1901917195679644028, -3162491013759341194, 4504096255165412380, -6153970938063706533, 7629624894423042600, -8991671401034152332, 9872640596337117480, -10316982245734798948, 10175111944837737640, -9593722623596635772, 8601620287488915560, -7406147203295120103, 6098830789270642500, -4839626143719155902, 3692299485756843460, -2720663909171194758, 1936855297933099380, -1333614280328304702, 890943451987478100, -576283890645163173, 362852545149233520, -221454674230081672, 131845233790050160, -76210224159526648, 43008557831138800, -23621178638983016, 12658912430915696, -6623346460546325, 3374118861034388, -1684751687130550, 815777408435476, -389042552484806, 178829257814180, -81470961060198, 35473135859460, -15436239806295, 6348320365032, -2638638531372, 1021729271016, -405411121508, 147030300392, -55593303644, 18708227240, -6685491669, 2045907420, -694979442, 191502684, -58992282, 13083372, -3934098, 782604, -173151]
private def helper_g2_base4_sharp_D : List ℤ := [1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000]
private lemma helper_g2_base4_sharp_eq {v : ℝ} (hv : 2 ≤ v) :
    (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) = evalPoly helper_g2_base4_sharp_N v / evalPoly helper_g2_base4_sharp_D v := by
  have s1_d : evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s1 : ((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) = evalPoly [-8075291, 20991164, -52253988, 84900132, -114437952, 138495804, -140177732, 124787780, -101509134, 71584980, -45864972, 26938764, -13693752, 6337332, -2472588, 782604, -173151] v / evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000, 45000] v := helper_g2_core4_eq hv
  have s2_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s2 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s3_d : evalPoly [145, 0, 92, 0, 22, 0, -4, 0, 1] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s3 : (d2OfV v / (1 - d2OfV v)) = evalPoly [-136, 0, -68, 0, 0, 0, 12] v / evalPoly [145, 0, 92, 0, 22, 0, -4, 0, 1] v := by
    rw [eq_div_iff s3_d]; unfold d2OfV rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h1 : (v ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    have h4 : 1 - (1 - 16 * (1 + (((v ^ 2 - 1) / 4) ^ 2 / ((v ^ 2 + 3) / 4)) ^ 2) / (v ^ 2 + 1) ^ 2) = 16 * (1 + (((v ^ 2 - 1) / 4) ^ 2 / ((v ^ 2 + 3) / 4)) ^ 2) / (v ^ 2 + 1) ^ 2 := by ring
    rw [h4]; have h4ne : (16 * (1 + (((v ^ 2 - 1) / 4) ^ 2 / ((v ^ 2 + 3) / 4)) ^ 2) / (v ^ 2 + 1) ^ 2 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h1, h3, h4ne]; ring
  have s4_d : evalPoly [40601762355, 0, 152915728350, 0, 288369069450, 0, 353556645750, 0, 314477931075, 0, 215819319720, 0, 119452575000, 0, 55177835400, 0, 21849400950, 0, 7543113300, 0, 2294224380, 0, 618449700, 0, 148798350, 0, 31866600, 0, 6082200, 0, 1022280, 0, 153975, 0, 18750, 0, 2250, 0, 150, 0, 15] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : logLb3 ((d2OfV v / (1 - d2OfV v))) = evalPoly [-99078478328, 0, -329782119740, 0, -533268539200, 0, -538313280540, 0, -375149193760, 0, -190147262144, 0, -72767103520, 0, -21186956960, 0, -4100433680, 0, 93849960, 0, 501679520, 0, 243776840, 0, 75946080, 0, 20377440, 0, 4991520, 0, 1004736, 0, 141000, 0, 21300, 0, 1440, 0, 180] v / evalPoly [40601762355, 0, 152915728350, 0, 288369069450, 0, 353556645750, 0, 314477931075, 0, 215819319720, 0, 119452575000, 0, 55177835400, 0, 21849400950, 0, 7543113300, 0, 2294224380, 0, 618449700, 0, 148798350, 0, 31866600, 0, 6082200, 0, 1022280, 0, 153975, 0, 18750, 0, 2250, 0, 150, 0, 15] v := by
    refine (congrArg logLb3 s3).trans ?_
    exact rat_comp_eq (P := [0, 480, 960, 760, 280, 46]) (Q := [480, 1200, 1200, 600, 150, 15]) (deg := 5) (G := [32])
      (hF := fun z hz => logLb3_rat_eq z hz) (hV := s3_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [40601762355, 0, 152915728350, 0, 288369069450, 0, 353556645750, 0, 314477931075, 0, 215819319720, 0, 119452575000, 0, 55177835400, 0, 21849400950, 0, 7543113300, 0, 2294224380, 0, 618449700, 0, 148798350, 0, 31866600, 0, 6082200, 0, 1022280, 0, 153975, 0, 18750, 0, 2250, 0, 150, 0, 15] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v)))) = evalPoly [-49539239164, 0, -164891059870, 0, -266634269600, 0, -269156640270, 0, -187574596880, 0, -95073631072, 0, -36383551760, 0, -10593478480, 0, -2050216840, 0, 46924980, 0, 250839760, 0, 121888420, 0, 37973040, 0, 10188720, 0, 2495760, 0, 502368, 0, 70500, 0, 10650, 0, 720, 0, 90] v / evalPoly [40601762355, 0, 152915728350, 0, 288369069450, 0, 353556645750, 0, 314477931075, 0, 215819319720, 0, 119452575000, 0, 55177835400, 0, 21849400950, 0, 7543113300, 0, 2294224380, 0, 618449700, 0, 148798350, 0, 31866600, 0, 6082200, 0, 1022280, 0, 153975, 0, 18750, 0, 2250, 0, 150, 0, 15] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s6 : (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) = evalPoly [-23790100069360687, 64546671461772748, -249811157229222106, 509350827984004684, -1136409729567329114, 1901917195679644028, -3162491013759341194, 4504096255165412380, -6153970938063706533, 7629624894423042600, -8991671401034152332, 9872640596337117480, -10316982245734798948, 10175111944837737640, -9593722623596635772, 8601620287488915560, -7406147203295120103, 6098830789270642500, -4839626143719155902, 3692299485756843460, -2720663909171194758, 1936855297933099380, -1333614280328304702, 890943451987478100, -576283890645163173, 362852545149233520, -221454674230081672, 131845233790050160, -76210224159526648, 43008557831138800, -23621178638983016, 12658912430915696, -6623346460546325, 3374118861034388, -1684751687130550, 815777408435476, -389042552484806, 178829257814180, -81470961060198, 35473135859460, -15436239806295, 6348320365032, -2638638531372, 1021729271016, -405411121508, 147030300392, -55593303644, 18708227240, -6685491669, 2045907420, -694979442, 191502684, -58992282, 13083372, -3934098, 782604, -173151] v / evalPoly [1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_add_eq (G := [15]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s6

private def helper_g2_base4_poly_N : List ℤ := [1692921429, -7687795716, 10909805544, -7973683596, -1661590530, 14807257236, -27408563952, 35656818108, -38128967465, 34893949784, -28488696144, 21117327624, -14436874860, 9158968488, -5403500672, 3001283576, -1544436141, 742387308, -320740056, 126887364, -46774962, 14648580, -4280400, 782604, -173151]
private def helper_g2_base4_poly_D : List ℤ := [47385000, -189540000, 544320000, -1229580000, 2218590000, -3484620000, 4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000, 3015540000, -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000, 11790000, -3420000, 1080000, -180000, 45000]
private lemma helper_g2_base4_poly_eq {v : ℝ} (hv : 2 ≤ v) :
    (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) = evalPoly helper_g2_base4_poly_N v / evalPoly helper_g2_base4_poly_D v := by
  have s1_d : evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s1 : ((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) = evalPoly [-8075291, 20991164, -52253988, 84900132, -114437952, 138495804, -140177732, 124787780, -101509134, 71584980, -45864972, 26938764, -13693752, 6337332, -2472588, 782604, -173151] v / evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000, 45000] v := helper_g2_core4_eq hv
  have s2_d : evalPoly [9, 0, 24, 0, 22, 0, 8, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (d2OfV v) = evalPoly [-136, 0, -68, 0, 0, 0, 12] v / evalPoly [9, 0, 24, 0, 22, 0, 8, 0, 1] v := by
    rw [eq_div_iff s2_d]; unfold d2OfV rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h1 : (v ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h1, h3]; ring
  have s3_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s3 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s4_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s4 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s5_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : ((d2OfV v) * (d2OfV v)) = evalPoly [18496, 0, 18496, 0, 4624, 0, -3264, 0, -1632, 0, 0, 0, 144] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s2 s2).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s2_d) (hD2 := s2_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v))) = evalPoly [9248, 0, 9248, 0, 2312, 0, -1632, 0, -816, 0, 0, 0, 72] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s5).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s4_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))) = evalPoly [8024, 0, 5372, 0, -2312, 0, -4108, 0, -1208, 0, 196, 0, 168, 0, 12] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s2 s6).trans ?_
    exact rat_add_eq (G := [9, 0, 24, 0, 22, 0, 8, 0, 1]) (hD1 := s2_d) (hD2 := s6_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v))))) = evalPoly [4012, 0, 2686, 0, -1156, 0, -2054, 0, -604, 0, 98, 0, 84, 0, 6] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s3 s7).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s3_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [47385000, -189540000, 544320000, -1229580000, 2218590000, -3484620000, 4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000, 3015540000, -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000, 11790000, -3420000, 1080000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s9 : (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) = evalPoly [1692921429, -7687795716, 10909805544, -7973683596, -1661590530, 14807257236, -27408563952, 35656818108, -38128967465, 34893949784, -28488696144, 21117327624, -14436874860, 9158968488, -5403500672, 3001283576, -1544436141, 742387308, -320740056, 126887364, -46774962, 14648580, -4280400, 782604, -173151] v / evalPoly [47385000, -189540000, 544320000, -1229580000, 2218590000, -3484620000, 4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000, 3015540000, -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000, 11790000, -3420000, 1080000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s1 s8).trans ?_
    exact rat_add_eq (G := [1, 0, 4, 0, 6, 0, 4, 0, 1]) (hD1 := s1_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s9

private def sur_1a_02_N : List ℤ := [0, 0, 0, 0, 4, 60, 408, 2016, 7344, 16560, 24480, 36720, 27360]
private def sur_1a_02_D : List ℤ := [1, 20, 182, 1093, 5106, 19308, 57996, 133164, 222480, 256320, 194400, 90720, 17280]
private lemma sur_1a_02_eq {y : ℝ} (hy : 0 < y) :
    ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y))))) = evalPoly sur_1a_02_N y / evalPoly sur_1a_02_D y := by
  have s1_d : evalPoly [1, 5, 5, 4] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) = evalPoly [0, 0, 0, 0, 4] y / evalPoly [1, 5, 5, 4] y := by simp [evalPoly]; ring
  have s2_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s3_d : evalPoly [1, 6, 30, 120, 360, 720, 720] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : expNegUb6Fn ((1 / y)) = evalPoly [0, 0, 0, 0, 0, 0, 720] y / evalPoly [1, 6, 30, 120, 360, 720, 720] y := by
    refine (congrArg expNegUb6Fn s2).trans ?_
    exact rat_comp_eq (P := [720]) (Q := [720, 720, 360, 120, 30, 6, 1]) (deg := 6) (G := [1])
      (hF := fun z hz => expNegUb6_rat_eq z hz) (hV := s2_d) (hD := s3_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : padeR3 ((1 / y)) = evalPoly [0, 1, 8, 11] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg padeR3 s2).trans ?_
    exact rat_comp_eq (P := [11, 8, 1]) (Q := [6, 18, 9, 1]) (deg := 3) (G := [1])
      (hF := fun z hz => padeR3_rat_eq z hz) (hV := s2_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : y = evalPoly [0, 1] y / evalPoly [1] y := by simp [evalPoly]
  have s6_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : (y - padeR3 ((1 / y))) = evalPoly [0, 0, 1, 7, 6] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s5 s4).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s5_d) (hD2 := s4_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280, 4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 720, 5040, 4320] y / evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280, 4320] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s3 s6).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s3_d) (hD2 := s6_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [1, 20, 182, 1093, 5106, 19308, 57996, 133164, 222480, 256320, 194400, 90720, 17280] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y))))) = evalPoly [0, 0, 0, 0, 4, 60, 408, 2016, 7344, 16560, 24480, 36720, 27360] y / evalPoly [1, 20, 182, 1093, 5106, 19308, 57996, 133164, 222480, 256320, 194400, 90720, 17280] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s7).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s1_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s8

private def sur_1a_24_N : List ℤ := [-30000, -135000, -193604, -515926, 5372, -257599, 426671, 190373, 151948]
private def sur_1a_24_D : List ℤ := [0, 0, 120000, 780000, 1590000, 1845000, 1245000, 435000, 60000]
private lemma sur_1a_24_eq {y : ℝ} (hy : 2 ≤ y) :
    ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) = evalPoly sur_1a_24_N y / evalPoly sur_1a_24_D y := by
  have s1_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s2_d : evalPoly [0, 0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : yeSmall2Fn ((1 / y)) = evalPoly [2500, -5000, -4227, 10000] y / evalPoly [0, 0, 10000] y := by
    refine (congrArg yeSmall2Fn s1).trans ?_
    exact rat_comp_eq (P := [10000, -4227, -5000, 2500]) (Q := [0, 10000]) (deg := 3) (G := [1])
      (hF := fun z hz => yeSmall2_rat_eq z hz) (hV := s1_d) (hD := s2_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s3_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s3 : (6931 / 10000 : ℝ) = evalPoly [6931] y / evalPoly [10000] y := by simp [evalPoly]
  have s4_d : evalPoly [2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : ((y - 2) / 2) = evalPoly [-2, 1] y / evalPoly [2] y := by simp [evalPoly]; ring
  have s5_d : evalPoly [24, 36, 18, 3] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : logLb2 (((y - 2) / 2)) = evalPoly [-64, 0, 0, 8] y / evalPoly [24, 36, 18, 3] y := by
    refine (congrArg logLb2 s4).trans ?_
    exact rat_comp_eq (P := [0, 24, 24, 8]) (Q := [24, 36, 18, 3]) (deg := 3) (G := [1])
      (hF := fun z hz => logLb2_rat_eq z hz) (hV := s4_d) (hD := s5_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [240000, 360000, 180000, 30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))) = evalPoly [-473656, 249516, 124758, 100793] y / evalPoly [240000, 360000, 180000, 30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s3 s5).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s3_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1, 5, 5, 4] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) = evalPoly [0, 0, 0, 0, 4] y / evalPoly [1, 5, 5, 4] y := by simp [evalPoly]; ring
  have s8_d : evalPoly [0, 0, 120000, 180000, 90000, 15000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : (yeSmall2Fn ((1 / y)) - ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2)))) = evalPoly [30000, -15000, 118604, -122094, 72078, 33263, 15000] y / evalPoly [0, 0, 120000, 180000, 90000, 15000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s6).trans ?_
    exact rat_sub_eq (G := [20000]) (hD1 := s2_d) (hD2 := s6_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [0, 0, 120000, 780000, 1590000, 1845000, 1245000, 435000, 60000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) = evalPoly [-30000, -135000, -193604, -515926, 5372, -257599, 426671, 190373, 151948] y / evalPoly [0, 0, 120000, 780000, 1590000, 1845000, 1245000, 435000, 60000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s7 s8).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s7_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s9

private def sur_1a_4oo_N : List ℤ := [-2500, -7500, 30589, 95445, 60445, 22356]
private def sur_1a_4oo_D : List ℤ := [0, 0, 10000, 50000, 50000, 40000]
private lemma sur_1a_4oo_eq {y : ℝ} (hy : 4 ≤ y) :
    ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - (13862 / 10000 : ℝ))) = evalPoly sur_1a_4oo_N y / evalPoly sur_1a_4oo_D y := by
  have s1_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s2_d : evalPoly [0, 0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : yeSmall2Fn ((1 / y)) = evalPoly [2500, -5000, -4227, 10000] y / evalPoly [0, 0, 10000] y := by
    refine (congrArg yeSmall2Fn s1).trans ?_
    exact rat_comp_eq (P := [10000, -4227, -5000, 2500]) (Q := [0, 10000]) (deg := 3) (G := [1])
      (hF := fun z hz => yeSmall2_rat_eq z hz) (hV := s1_d) (hD := s2_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s3_d : evalPoly [1, 5, 5, 4] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) = evalPoly [0, 0, 0, 0, 4] y / evalPoly [1, 5, 5, 4] y := by simp [evalPoly]; ring
  have s4_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s4 : (13862 / 10000 : ℝ) = evalPoly [13862] y / evalPoly [10000] y := by simp [evalPoly]
  have s5_d : evalPoly [0, 0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : (yeSmall2Fn ((1 / y)) - (13862 / 10000 : ℝ)) = evalPoly [2500, -5000, -18089, 10000] y / evalPoly [0, 0, 10000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_sub_eq (G := [10000]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 10000, 50000, 50000, 40000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - (13862 / 10000 : ℝ))) = evalPoly [-2500, -7500, 30589, 95445, 60445, 22356] y / evalPoly [0, 0, 10000, 50000, 50000, 40000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s3 s5).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s3_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s6

private def sur_lem_y2_N : List ℤ := [-1, -2, 0, 2]
private def sur_lem_y2_D : List ℤ := [1, 2, 1]
private lemma sur_lem_y2_eq {y : ℝ} (hy : 2 ≤ y) :
    (y ^ 2 - (1 + rOfY y ^ 2)) = evalPoly sur_lem_y2_N y / evalPoly sur_lem_y2_D y := by
  have s1_d : evalPoly [1, 2, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (y ^ 2 - (1 + rOfY y ^ 2)) = evalPoly [-1, -2, 0, 2] y / evalPoly [1, 2, 1] y := by
    unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1]; ring
  exact s1

private def sur_1b_lo_N : List ℤ := [0, 0, 0, 0, 225, 5450, 61290, 445281, 2338232, 8873988, 23451348, 42292116, 53959176, 55706256, 50123520, 24360480, -16528320, -31812480, -15655680, -2073600]
private def sur_1b_lo_D : List ℤ := [30, 840, 11010, 92610, 575640, 2848950, 11607000, 39177600, 108693240, 244517400, 439366320, 621021600, 679138560, 562507200, 341193600, 142560000, 36288000, 4147200]
private lemma sur_1b_lo_eq {y : ℝ} (hy : 0 < y) :
    ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) = evalPoly sur_1b_lo_N y / evalPoly sur_1b_lo_D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (4 : ℝ) = evalPoly [4] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [1, 6, 30, 120, 360, 720, 720] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : expNegUb6Fn ((1 / y)) = evalPoly [0, 0, 0, 0, 0, 0, 720] y / evalPoly [1, 6, 30, 120, 360, 720, 720] y := by
    refine (congrArg expNegUb6Fn s3).trans ?_
    exact rat_comp_eq (P := [720]) (Q := [720, 720, 360, 120, 30, 6, 1]) (deg := 6) (G := [1])
      (hF := fun z hz => expNegUb6_rat_eq z hz) (hV := s3_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : padeR3 ((1 / y)) = evalPoly [0, 1, 8, 11] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg padeR3 s3).trans ?_
    exact rat_comp_eq (P := [11, 8, 1]) (Q := [6, 18, 9, 1]) (deg := 3) (G := [1])
      (hF := fun z hz => padeR3_rat_eq z hz) (hV := s3_d) (hD := s5_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : y = evalPoly [0, 1] y / evalPoly [1] y := by simp [evalPoly]
  have s7_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (y - padeR3 ((1 / y))) = evalPoly [0, 0, 1, 7, 6] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s5).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s6_d) (hD2 := s5_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280, 4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 720, 5040, 4320] y / evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280, 4320] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600, 4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y))))) = evalPoly [0, 0, 0, 1, 15, 102, 504, 2016, 5580, 8640, 11520, 7920] y / evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600, 4320] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s8).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600, 4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : ((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) = evalPoly [0, 0, 0, 4, 60, 408, 2016, 8064, 22320, 34560, 46080, 31680] y / evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600, 4320] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s9).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s9_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s12_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : (4 * y) = evalPoly [0, 4] y / evalPoly [1] y := by simp [evalPoly]; ring
  have s13_d : evalPoly [15, 150, 540, 840, 480] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : logUb2 ((4 * y)) = evalPoly [0, 60, 480, 1280, 1280, 192] y / evalPoly [15, 150, 540, 840, 480] y := by
    refine (congrArg logUb2 s12).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210, 30]) (deg := 5) (G := [16])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s12_d) (hD := s13_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [15, 165, 705, 1530, 1860, 1320, 480] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y))) = evalPoly [0, 0, 0, 60, 480, 1280, 1280, 192] y / evalPoly [15, 165, 705, 1530, 1860, 1320, 480] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s11 s13).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s11_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s15 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s16_d : evalPoly [1, 2, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : (rOfY y ^ 2) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [1, 2, 1] y := by
    rw [eq_div_iff s16_d]; unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1]; ring
  have s17_d : evalPoly [2, 4, 2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : ((1 / 2 : ℝ) * (rOfY y ^ 2)) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [2, 4, 2] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s15 s16).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s15_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [15, 390, 4710, 36495, 210120, 967740, 3657900, 11305260, 28078200, 54797040, 82010880, 91692000, 74174400, 41212800, 13996800, 2073600] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) = evalPoly [0, 0, 0, 0, 120, 2680, 27520, 183168, 880320, 2977056, 6720192, 10381248, 13536000, 17798400, 16934400, 6359040, -829440] y / evalPoly [15, 390, 4710, 36495, 210120, 967740, 3657900, 11305260, 28078200, 54797040, 82010880, 91692000, 74174400, 41212800, 13996800, 2073600] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s14).trans ?_
    exact rat_sub_eq (G := [1, 1, 1]) (hD1 := s10_d) (hD2 := s14_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [30, 840, 11010, 92610, 575640, 2848950, 11607000, 39177600, 108693240, 244517400, 439366320, 621021600, 679138560, 562507200, 341193600, 142560000, 36288000, 4147200] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) = evalPoly [0, 0, 0, 0, 225, 5450, 61290, 445281, 2338232, 8873988, 23451348, 42292116, 53959176, 55706256, 50123520, 24360480, -16528320, -31812480, -15655680, -2073600] y / evalPoly [30, 840, 11010, 92610, 575640, 2848950, 11607000, 39177600, 108693240, 244517400, 439366320, 621021600, 679138560, 562507200, 341193600, 142560000, 36288000, 4147200] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s18 s17).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s18_d) (hD2 := s17_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s19

private def sur_1b_mid_N : List ℤ := [0, 0, 0, 0, 3600, 180800, 4169440, 60589136, 640980768, 5379150016, 37687687456, 225032422400, 1139995163632, 4820881045856, 16771188876672, 47687508578608, 111169939702064, 215144372834720, 352853189729680, 502198009092656, 630485545198237, 698768971979948, 678063516390234, 577858695666201, 444576347060394, 317683166481924, 207563547485720, 119485391642312, 62578075118352, 32239096198944, 14936361113280, 5256469555200, 1846602362880, 841026977280, 143489525760, -36399283200, 22459852800, 3619123200, -7780147200, -464486400]
private def sur_1b_mid_D : List ℤ := [480, 25920, 648480, 10255200, 117797040, 1067208480, 8039709600, 52017505200, 293958531480, 1459732281840, 6367686285720, 24322627502520, 81023832395820, 234529948966200, 588293794836600, 1277024416725660, 2399466785151960, 3911133301798680, 5556125084521260, 6929953967987040, 7665244965406800, 7605926239888380, 6843166098953880, 5624943039156720, 4240378464534240, 2937714495683040, 1874948875707840, 1104799660417920, 600402649094400, 299616930201600, 136865803161600, 57149022873600, 21574386892800, 7185507840000, 2084576256000, 523708416000, 99864576000, 9289728000]
private lemma sur_1b_mid_eq {y : ℝ} (hy : 0 < y) :
    ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) = evalPoly sur_1b_mid_N y / evalPoly sur_1b_mid_D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (4 : ℝ) = evalPoly [4] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [1, 8, 56, 336, 1680, 6720, 20160, 40320, 40320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : expNegUb8Fn ((1 / y)) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 40320] y / evalPoly [1, 8, 56, 336, 1680, 6720, 20160, 40320, 40320] y := by
    refine (congrArg expNegUb8Fn s3).trans ?_
    exact rat_comp_eq (P := [40320]) (Q := [40320, 40320, 20160, 6720, 1680, 336, 56, 8, 1]) (deg := 8) (G := [1])
      (hF := fun z hz => expNegUb8_rat_eq z hz) (hV := s3_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [1, 25, 200, 600, 600, 120] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : padeR5 ((1 / y)) = evalPoly [0, 1, 24, 177, 444, 274] y / evalPoly [1, 25, 200, 600, 600, 120] y := by
    refine (congrArg padeR5 s3).trans ?_
    exact rat_comp_eq (P := [274, 444, 177, 24, 1]) (Q := [120, 600, 600, 200, 25, 1]) (deg := 5) (G := [1])
      (hF := fun z hz => padeR5_rat_eq z hz) (hV := s3_d) (hD := s5_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : y = evalPoly [0, 1] y / evalPoly [1] y := by simp [evalPoly]
  have s7_d : evalPoly [1, 25, 200, 600, 600, 120] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (y - padeR5 ((1 / y))) = evalPoly [0, 0, 1, 23, 156, 326, 120] y / evalPoly [1, 25, 200, 600, 600, 120] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s5).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s6_d) (hD2 := s5_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [1, 33, 456, 3936, 26680, 154440, 760320, 3104640, 10160640, 25401600, 45158400, 50803200, 29030400, 4838400] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y)))) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40320, 927360, 6289920, 13144320, 4838400] y / evalPoly [1, 33, 456, 3936, 26680, 154440, 760320, 3104640, 10160640, 25401600, 45158400, 50803200, 29030400, 4838400] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [1, 34, 490, 4425, 31072, 185056, 941440, 4019400, 14025600, 38666880, 80720640, 121363200, 124992000, 84672000, 33868800, 4838400] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y))))) = evalPoly [0, 0, 0, 1, 33, 456, 3936, 26680, 154440, 760320, 3064320, 9192960, 18144000, 24796800, 26530560, 11047680] y / evalPoly [1, 34, 490, 4425, 31072, 185056, 941440, 4019400, 14025600, 38666880, 80720640, 121363200, 124992000, 84672000, 33868800, 4838400] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s8).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1, 34, 490, 4425, 31072, 185056, 941440, 4019400, 14025600, 38666880, 80720640, 121363200, 124992000, 84672000, 33868800, 4838400] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : ((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) = evalPoly [0, 0, 0, 4, 132, 1824, 15744, 106720, 617760, 3041280, 12257280, 36771840, 72576000, 99187200, 106122240, 44190720] y / evalPoly [1, 34, 490, 4425, 31072, 185056, 941440, 4019400, 14025600, 38666880, 80720640, 121363200, 124992000, 84672000, 33868800, 4838400] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s9).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s9_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s12_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : (4 * y) = evalPoly [0, 4] y / evalPoly [1] y := by simp [evalPoly]; ring
  have s13_d : evalPoly [15, 150, 540, 840, 480] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : logUb2 ((4 * y)) = evalPoly [0, 60, 480, 1280, 1280, 192] y / evalPoly [15, 150, 540, 840, 480] y := by
    refine (congrArg logUb2 s12).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210, 30]) (deg := 5) (G := [16])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s12_d) (hD := s13_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [15, 165, 705, 1530, 1860, 1320, 480] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y))) = evalPoly [0, 0, 0, 60, 480, 1280, 1280, 192] y / evalPoly [15, 165, 705, 1530, 1860, 1320, 480] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s11 s13).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s11_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s15 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s16_d : evalPoly [1, 2, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : (rOfY y ^ 2) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [1, 2, 1] y := by
    rw [eq_div_iff s16_d]; unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1]; ring
  have s17_d : evalPoly [240, 2400, 10800, 28800, 51000, 65280, 67200, 62400, 53340, 39240, 25140, 15600, 8910, 4080, 1800, 840, 240, 60, 30] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : logUb2 ((rOfY y ^ 2)) = evalPoly [0, 0, 0, 0, 240, 1920, 6720, 13440, 17280, 16320, 13920, 11520, 7760, 4160, 2400, 1280, 400, 160, 80, 0, 3] y / evalPoly [240, 2400, 10800, 28800, 51000, 65280, 67200, 62400, 53340, 39240, 25140, 15600, 8910, 4080, 1800, 840, 240, 60, 30] y := by
    refine (congrArg logUb2 s16).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210, 30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s16_d) (hD := s17_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [480, 4800, 21600, 57600, 102000, 130560, 134400, 124800, 106680, 78480, 50280, 31200, 17820, 8160, 3600, 1680, 480, 120, 60] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2))) = evalPoly [0, 0, 0, 0, 240, 1920, 6720, 13440, 17280, 16320, 13920, 11520, 7760, 4160, 2400, 1280, 400, 160, 80, 0, 3] y / evalPoly [480, 4800, 21600, 57600, 102000, 130560, 134400, 124800, 106680, 78480, 50280, 31200, 17820, 8160, 3600, 1680, 480, 120, 60] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s15 s17).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s15_d) (hD2 := s17_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [15, 660, 12990, 159075, 1423470, 10254060, 62611080, 329661720, 1492033200, 5733955680, 18412852800, 48519475200, 102880972800, 171920448000, 221395507200, 214123392000, 150135552000, 71705088000, 20321280000, 2322432000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) = evalPoly [0, 0, 0, 0, 120, 4840, 85840, 943968, 7670784, 50986048, 287022208, 1326723840, 4696542720, 11959119360, 21592811520, 30361605120, 40155494400, 47435673600, 34952601600, 9444556800, -928972800] y / evalPoly [15, 660, 12990, 159075, 1423470, 10254060, 62611080, 329661720, 1492033200, 5733955680, 18412852800, 48519475200, 102880972800, 171920448000, 221395507200, 214123392000, 150135552000, 71705088000, 20321280000, 2322432000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s14).trans ?_
    exact rat_sub_eq (G := [1, 1, 1]) (hD1 := s10_d) (hD2 := s14_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s20_d : evalPoly [480, 25920, 648480, 10255200, 117797040, 1067208480, 8039709600, 52017505200, 293958531480, 1459732281840, 6367686285720, 24322627502520, 81023832395820, 234529948966200, 588293794836600, 1277024416725660, 2399466785151960, 3911133301798680, 5556125084521260, 6929953967987040, 7665244965406800, 7605926239888380, 6843166098953880, 5624943039156720, 4240378464534240, 2937714495683040, 1874948875707840, 1104799660417920, 600402649094400, 299616930201600, 136865803161600, 57149022873600, 21574386892800, 7185507840000, 2084576256000, 523708416000, 99864576000, 9289728000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s20 : ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) = evalPoly [0, 0, 0, 0, 3600, 180800, 4169440, 60589136, 640980768, 5379150016, 37687687456, 225032422400, 1139995163632, 4820881045856, 16771188876672, 47687508578608, 111169939702064, 215144372834720, 352853189729680, 502198009092656, 630485545198237, 698768971979948, 678063516390234, 577858695666201, 444576347060394, 317683166481924, 207563547485720, 119485391642312, 62578075118352, 32239096198944, 14936361113280, 5256469555200, 1846602362880, 841026977280, 143489525760, -36399283200, 22459852800, 3619123200, -7780147200, -464486400] y / evalPoly [480, 25920, 648480, 10255200, 117797040, 1067208480, 8039709600, 52017505200, 293958531480, 1459732281840, 6367686285720, 24322627502520, 81023832395820, 234529948966200, 588293794836600, 1277024416725660, 2399466785151960, 3911133301798680, 5556125084521260, 6929953967987040, 7665244965406800, 7605926239888380, 6843166098953880, 5624943039156720, 4240378464534240, 2937714495683040, 1874948875707840, 1104799660417920, 600402649094400, 299616930201600, 136865803161600, 57149022873600, 21574386892800, 7185507840000, 2084576256000, 523708416000, 99864576000, 9289728000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s19 s18).trans ?_
    exact rat_sub_eq (G := [15]) (hD1 := s19_d) (hD2 := s18_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s20

private def sur_1b_hi_N : List ℤ := [-30000, -35000, -237500, 898750, -156778, 2107430, -770134, -463881, -390213, 272163]
private def sur_1b_hi_D : List ℤ := [0, 0, 0, 0, 720000, 1800000, 2340000, 1710000, 630000, 90000]
private lemma sur_1b_hi_eq {y : ℝ} (hy : 2 ≤ y) :
    ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) = evalPoly sur_1b_hi_N y / evalPoly sur_1b_hi_D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (4 : ℝ) = evalPoly [4] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [0, 0, 0, 0, 180000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : yeSmall4Fn ((1 / y)) = evalPoly [1875, -2500, 15000, -90000, -76086, 180000] y / evalPoly [0, 0, 0, 0, 180000] y := by
    refine (congrArg yeSmall4Fn s3).trans ?_
    exact rat_comp_eq (P := [180000, -76086, -90000, 15000, -2500, 1875]) (Q := [0, 180000]) (deg := 5) (G := [1])
      (hF := fun z hz => yeSmall4_rat_eq z hz) (hV := s3_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [0, 0, 0, 0, 180000, 180000, 180000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y))) = evalPoly [-1875, 625, -14375, 77500, 151086, -13914, -103914] y / evalPoly [0, 0, 0, 0, 180000, 180000, 180000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 0, 0, 45000, 45000, 45000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) = evalPoly [-1875, 625, -14375, 77500, 151086, -13914, -103914] y / evalPoly [0, 0, 0, 0, 45000, 45000, 45000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (3 - y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [3, 3, 2] y / evalPoly [1, 1, 1] y := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    simp [evalPoly]; field_simp [hq]; ring
  have s8_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s8 : (6931 / 10000 : ℝ) = evalPoly [6931] y / evalPoly [10000] y := by simp [evalPoly]
  have s9_d : evalPoly [2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((y - 2) / 2) = evalPoly [-2, 1] y / evalPoly [2] y := by simp [evalPoly]; ring
  have s10_d : evalPoly [24, 36, 18, 3] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : logLb2 (((y - 2) / 2)) = evalPoly [-64, 0, 0, 8] y / evalPoly [24, 36, 18, 3] y := by
    refine (congrArg logLb2 s9).trans ?_
    exact rat_comp_eq (P := [0, 24, 24, 8]) (Q := [24, 36, 18, 3]) (deg := 3) (G := [1])
      (hF := fun z hz => logLb2_rat_eq z hz) (hV := s9_d) (hD := s10_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [240000, 360000, 180000, 30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))) = evalPoly [-473656, 249516, 124758, 100793] y / evalPoly [240000, 360000, 180000, 30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s8 s10).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s8_d) (hD2 := s10_d) (hD := s11_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [240000, 600000, 780000, 570000, 210000, 30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : ((3 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2)))) = evalPoly [-1420968, -672420, 175510, 1175685, 551895, 201586] y / evalPoly [240000, 600000, 780000, 570000, 210000, 30000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s11).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s7_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [0, 4] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : (1 / (4 * y)) = evalPoly [1] y / evalPoly [0, 4] y := by simp [evalPoly]; ring
  have s14_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s15_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s15 : (13863 / 10000 : ℝ) = evalPoly [13863] y / evalPoly [10000] y := by simp [evalPoly]
  have s16_d : evalPoly [0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : ((13863 / 10000 : ℝ) + (1 / (4 * y))) = evalPoly [2500, 13863] y / evalPoly [0, 10000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s15 s13).trans ?_
    exact rat_add_eq (G := [4]) (hD1 := s15_d) (hD2 := s13_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y)))) = evalPoly [0, 2500, 13863] y / evalPoly [10000, 10000, 10000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s14 s16).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s14_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [0, 0, 0, 0, 720000, 1800000, 2340000, 1710000, 630000, 90000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) = evalPoly [-30000, -35000, -237500, 898750, -156778, 2287430, 498002, 1168323, 380889, 396930] y / evalPoly [0, 0, 0, 0, 720000, 1800000, 2340000, 1710000, 630000, 90000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s6 s12).trans ?_
    exact rat_add_eq (G := [15000, 15000, 15000]) (hD1 := s6_d) (hD2 := s12_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [0, 0, 0, 0, 720000, 1800000, 2340000, 1710000, 630000, 90000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) = evalPoly [-30000, -35000, -237500, 898750, -156778, 2107430, -770134, -463881, -390213, 272163] y / evalPoly [0, 0, 0, 0, 720000, 1800000, 2340000, 1710000, 630000, 90000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s18 s17).trans ?_
    exact rat_sub_eq (G := [10000, 10000, 10000]) (hD1 := s18_d) (hD2 := s17_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s19

private def sur_1b_8oo_N : List ℤ := [-10000, 10000, 89290, 56790, 4633]
private def sur_1b_8oo_D : List ℤ := [0, 0, 10000, 10000, 10000]
private lemma sur_1b_8oo_eq {y : ℝ} (hy : 8 ≤ y) :
    ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y + 1)) * (20794 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) = evalPoly sur_1b_8oo_N y / evalPoly sur_1b_8oo_D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (4 : ℝ) = evalPoly [4] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [0, 0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : yeSmall2Fn ((1 / y)) = evalPoly [2500, -5000, -4227, 10000] y / evalPoly [0, 0, 10000] y := by
    refine (congrArg yeSmall2Fn s3).trans ?_
    exact rat_comp_eq (P := [10000, -4227, -5000, 2500]) (Q := [0, 10000]) (deg := 3) (G := [1])
      (hF := fun z hz => yeSmall2_rat_eq z hz) (hV := s3_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [0, 0, 10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y))) = evalPoly [-2500, 2500, 6727, -773, -5773] y / evalPoly [0, 0, 10000, 10000, 10000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 2500, 2500, 2500] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) = evalPoly [-2500, 2500, 6727, -773, -5773] y / evalPoly [0, 0, 2500, 2500, 2500] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (3 - y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [3, 3, 2] y / evalPoly [1, 1, 1] y := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    simp [evalPoly]; field_simp [hq]; ring
  have s8_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s8 : (20794 / 10000 : ℝ) = evalPoly [20794] y / evalPoly [10000] y := by simp [evalPoly]
  have s9_d : evalPoly [5000, 5000, 5000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((3 - y ^ 2 / (y ^ 2 + y + 1)) * (20794 / 10000 : ℝ)) = evalPoly [31191, 31191, 20794] y / evalPoly [5000, 5000, 5000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s8).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s7_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [0, 4] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : (1 / (4 * y)) = evalPoly [1] y / evalPoly [0, 4] y := by simp [evalPoly]; ring
  have s11_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s12_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s12 : (13863 / 10000 : ℝ) = evalPoly [13863] y / evalPoly [10000] y := by simp [evalPoly]
  have s13_d : evalPoly [0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : ((13863 / 10000 : ℝ) + (1 / (4 * y))) = evalPoly [2500, 13863] y / evalPoly [0, 10000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s12 s10).trans ?_
    exact rat_add_eq (G := [4]) (hD1 := s12_d) (hD2 := s10_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y)))) = evalPoly [0, 2500, 13863] y / evalPoly [10000, 10000, 10000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s11 s13).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s11_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [0, 0, 5000, 5000, 5000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s15 : (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y + 1)) * (20794 / 10000 : ℝ))) = evalPoly [-5000, 5000, 44645, 29645, 9248] y / evalPoly [0, 0, 5000, 5000, 5000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s6 s9).trans ?_
    exact rat_add_eq (G := [2500, 2500, 2500]) (hD1 := s6_d) (hD2 := s9_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s16_d : evalPoly [0, 0, 10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y + 1)) * (20794 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) = evalPoly [-10000, 10000, 89290, 56790, 4633] y / evalPoly [0, 0, 10000, 10000, 10000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s15 s14).trans ?_
    exact rat_sub_eq (G := [5000, 5000, 5000]) (hD1 := s15_d) (hD2 := s14_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s16

private def sur_lem_Delta3_pos_N : List ℤ := [0, 0, 3, 30, 81]
private def sur_lem_Delta3_pos_D : List ℤ := [1, 12, 54, 108, 81]
private lemma sur_lem_Delta3_pos_eq {y : ℝ} (hy : 0 < y) :
    (Delta3 y) = evalPoly sur_lem_Delta3_pos_N y / evalPoly sur_lem_Delta3_pos_D y := by
  have s1_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108, 81] y := by unfold Delta3; simp [evalPoly]; ring
  exact s1

private def sur_lem_Delta3_lt1_N : List ℤ := [1, 12, 51, 78]
private def sur_lem_Delta3_lt1_D : List ℤ := [1, 12, 54, 108, 81]
private lemma sur_lem_Delta3_lt1_eq {y : ℝ} (hy : 0 ≤ y) :
    ((1 : ℝ) - (Delta3 y)) = evalPoly sur_lem_Delta3_lt1_N y / evalPoly sur_lem_Delta3_lt1_D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (1 : ℝ) = evalPoly [1] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108, 81] y := by unfold Delta3; simp [evalPoly]; ring
  have s3_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : ((1 : ℝ) - (Delta3 y)) = evalPoly [1, 12, 51, 78] y / evalPoly [1, 12, 54, 108, 81] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s2).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s1_d) (hD2 := s2_d) (hD := s3_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s3

private def sur_2_lo_N : List ℤ := [0, 0, 0, 0, 320, 7160, 74720, 511332, 2485824, 8134641, 16325406, 16636707, -352278, -23950728, -38916180, -48978540, -52928640, -37791360, -13880160, -1749600]
private def sur_2_lo_D : List ℤ := [80, 2040, 24500, 191490, 1121810, 5278230, 20472360, 65533770, 171383310, 361259910, 605599380, 796896360, 811200960, 625843800, 353678400, 137635200, 32659200, 3499200]
private lemma sur_2_lo_eq {y : ℝ} (hy : 0 < y) :
    ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) = evalPoly sur_2_lo_N y / evalPoly sur_2_lo_D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (3 : ℝ) = evalPoly [3] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [1, 6, 30, 120, 360, 720, 720] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : expNegUb6Fn ((1 / y)) = evalPoly [0, 0, 0, 0, 0, 0, 720] y / evalPoly [1, 6, 30, 120, 360, 720, 720] y := by
    refine (congrArg expNegUb6Fn s3).trans ?_
    exact rat_comp_eq (P := [720]) (Q := [720, 720, 360, 120, 30, 6, 1]) (deg := 6) (G := [1])
      (hF := fun z hz => expNegUb6_rat_eq z hz) (hV := s3_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : padeR3 ((1 / y)) = evalPoly [0, 1, 8, 11] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg padeR3 s3).trans ?_
    exact rat_comp_eq (P := [11, 8, 1]) (Q := [6, 18, 9, 1]) (deg := 3) (G := [1])
      (hF := fun z hz => padeR3_rat_eq z hz) (hV := s3_d) (hD := s5_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : y = evalPoly [0, 1] y / evalPoly [1] y := by simp [evalPoly]
  have s7_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (y - padeR3 ((1 / y))) = evalPoly [0, 0, 1, 7, 6] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s5).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s6_d) (hD2 := s5_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280, 4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 720, 5040, 4320] y / evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280, 4320] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600, 4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y))))) = evalPoly [0, 0, 0, 1, 15, 102, 504, 2016, 5580, 8640, 11520, 7920] y / evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600, 4320] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s8).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600, 4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : ((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) = evalPoly [0, 0, 0, 3, 45, 306, 1512, 6048, 16740, 25920, 34560, 23760] y / evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600, 4320] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s9).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s9_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s12_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : (3 * y) = evalPoly [0, 3] y / evalPoly [1] y := by simp [evalPoly]; ring
  have s13_d : evalPoly [80, 600, 1620, 1890, 810] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : logUb2 ((3 * y)) = evalPoly [0, 240, 1440, 2880, 2160, 243] y / evalPoly [80, 600, 1620, 1890, 810] y := by
    refine (congrArg logUb2 s12).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210, 30]) (deg := 5) (G := [3])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s12_d) (hD := s13_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [80, 680, 2300, 4110, 4320, 2700, 810] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y))) = evalPoly [0, 0, 0, 240, 1440, 2880, 2160, 243] y / evalPoly [80, 680, 2300, 4110, 4320, 2700, 810] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s11 s13).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s11_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s15 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s16_d : evalPoly [1, 2, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : (rOfY y ^ 2) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [1, 2, 1] y := by
    rw [eq_div_iff s16_d]; unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1]; ring
  have s17_d : evalPoly [2, 4, 2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : ((1 / 2 : ℝ) * (rOfY y ^ 2)) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [2, 4, 2] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s15 s16).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s15_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [80, 1880, 20660, 148290, 804570, 3520800, 12626190, 36760590, 85235940, 154027440, 212308560, 218251800, 162388800, 82814400, 25660800, 3499200] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) = evalPoly [0, 0, 0, 0, 360, 7380, 69930, 438237, 1941705, 5573394, 9550008, 10343592, 12028500, 18662400, 17884800, 5715360, -1049760] y / evalPoly [80, 1880, 20660, 148290, 804570, 3520800, 12626190, 36760590, 85235940, 154027440, 212308560, 218251800, 162388800, 82814400, 25660800, 3499200] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s14).trans ?_
    exact rat_sub_eq (G := [1, 1, 1]) (hD1 := s10_d) (hD2 := s14_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [80, 2040, 24500, 191490, 1121810, 5278230, 20472360, 65533770, 171383310, 361259910, 605599380, 796896360, 811200960, 625843800, 353678400, 137635200, 32659200, 3499200] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) = evalPoly [0, 0, 0, 0, 320, 7160, 74720, 511332, 2485824, 8134641, 16325406, 16636707, -352278, -23950728, -38916180, -48978540, -52928640, -37791360, -13880160, -1749600] y / evalPoly [80, 2040, 24500, 191490, 1121810, 5278230, 20472360, 65533770, 171383310, 361259910, 605599380, 796896360, 811200960, 625843800, 353678400, 137635200, 32659200, 3499200] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s18 s17).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s18_d) (hD2 := s17_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s19

private def sur_lem_ehalf_N : List ℤ := [6, -6, 3, -1]
private def sur_lem_ehalf_D : List ℤ := [6]
private lemma sur_lem_ehalf_eq {u : ℝ} (hu : 0 ≤ u) :
    (1 - u + u ^ 2 / 2 - u ^ 3 / 6) = evalPoly sur_lem_ehalf_N u / evalPoly sur_lem_ehalf_D u := by
  have s1_d : evalPoly [6] u ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (1 - u + u ^ 2 / 2 - u ^ 3 / 6) = evalPoly [6, -6, 3, -1] u / evalPoly [6] u := by simp [evalPoly]; ring
  exact s1

private def sur_2_mid_N : List ℤ := [320, 14880, 313200, 4219960, 44483520, 424413480, 3979348640, 37384651380, 344403618280, 3019592375680, 24770636614120, 188703350887170, 1325268650788040, 8503565450426070, 49400484937725420, 257468053577289869, 1190478682329790674, 4799767013769026446, 16319189232863336495, 43024358533770218305, 61635451331293654730, -158080122155819997655, -1648055045922191859025, -7353766603267539001576, -20935780352636555202167, -26851633733470906813207, 105118764458678385429144, 927010713498438548768268, 4136981086737154217515155, 13787645171908898576622114, 37412392932034992654835158, 85487319621961169198681472, 167355492351371487444924936, 283717771524050443793329392, 419772659491697003576205264, 545554995081573517596857088, 626827486723052676796781568, 641513629973136221697680640, 590271589548390245000649984, 493349495283171154820938752, 377713338035472552204887040, 265815228305719184742475776, 171857120917452389982812160, 102179637812465612739624960, 56163429966137950906122240, 28570745358328300681789440, 13291093920906982211420160, 5593024232353547904614400, 2155272215936568931123200, 758892660583310032896000, 224264693120260217241600, 52382540173674125721600, 12191408772184276992000, 2048712583673806848000, -794966203041841152000, -401906601855811584000, -22749430293725184000]
private def sur_2_mid_D : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 377487360, 28122808320, 1003644518400, 23134454415360, 391792620994560, 5256115645317120, 58742529148846080, 566483752381317120, 4827437620175831040, 36890362873255034880, 254720200219573616640, 1593346198194428313600, 9026167368224011714560, 46220928951607268474880, 213431483755056660480000, 886487861810578707578880, 3304213384654919679344640, 11029532942194982942146560, 32915560661782359293952000, 87704822324751930851328000, 208460273737075229231677440, 441775611416756807056097280, 834838399084225842366382080, 1407903569587047123550863360, 2122482610049450171575173120, 2868234270960227752142438400, 3488246843311490914436382720, 3837466218609870773295513600, 3841353062023454245052743680, 3519639253264732171305615360, 2966799674390303783143342080, 2309047155661046489119457280, 1663109393906975579121254400, 1110189766051586041085952000, 687564320679002164160102400, 395145425792094616682496000, 210455834531699368053964800, 103598183596730212417536000, 46979345872225828601856000, 19540656207980667076608000, 7393625963100232482816000, 2510119805558055763968000, 752617155549997301760000, 195333349073863311360000, 41530348858433863680000, 6218177613618216960000, 454988605874503680000]
private lemma sur_2_mid_eq {y : ℝ} (hy : 0 < y) :
    (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) + ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) = evalPoly sur_2_mid_N y / evalPoly sur_2_mid_D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (3 : ℝ) = evalPoly [3] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [1, 10, 90, 720, 5040, 30240, 151200, 604800, 1814400, 3628800, 3628800] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : expNegUb10Fn ((1 / y)) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3628800] y / evalPoly [1, 10, 90, 720, 5040, 30240, 151200, 604800, 1814400, 3628800, 3628800] y := by
    refine (congrArg expNegUb10Fn s3).trans ?_
    exact rat_comp_eq (P := [3628800]) (Q := [3628800, 3628800, 1814400, 604800, 151200, 30240, 5040, 720, 90, 10, 1]) (deg := 10) (G := [1])
      (hF := fun z hz => expNegUb10_rat_eq z hz) (hV := s3_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [1, 25, 200, 600, 600, 120] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : padeR5 ((1 / y)) = evalPoly [0, 1, 24, 177, 444, 274] y / evalPoly [1, 25, 200, 600, 600, 120] y := by
    refine (congrArg padeR5 s3).trans ?_
    exact rat_comp_eq (P := [274, 444, 177, 24, 1]) (Q := [120, 600, 600, 200, 25, 1]) (deg := 5) (G := [1])
      (hF := fun z hz => padeR5_rat_eq z hz) (hV := s3_d) (hD := s5_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : y = evalPoly [0, 1] y / evalPoly [1] y := by simp [evalPoly]
  have s7_d : evalPoly [1, 25, 200, 600, 600, 120] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (y - padeR5 ((1 / y))) = evalPoly [0, 0, 1, 23, 156, 326, 120] y / evalPoly [1, 25, 200, 600, 600, 120] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s5).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s6_d) (hD2 := s5_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [1, 35, 540, 5570, 47640, 360360, 2402400, 13899600, 68428800, 279417600, 914457600, 2286144000, 4064256000, 4572288000, 2612736000, 435456000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3628800, 83462400, 566092800, 1182988800, 435456000] y / evalPoly [1, 35, 540, 5570, 47640, 360360, 2402400, 13899600, 68428800, 279417600, 914457600, 2286144000, 4064256000, 4572288000, 2612736000, 435456000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [1, 36, 576, 6145, 53750, 413570, 2810400, 16662360, 84730800, 361746000, 1262304000, 3480019200, 7264857600, 10922688000, 11249280000, 7620480000, 3048192000, 435456000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y))))) = evalPoly [0, 0, 0, 1, 35, 540, 5570, 47640, 360360, 2402400, 13899600, 68428800, 275788800, 827366400, 1632960000, 2231712000, 2387750400, 994291200] y / evalPoly [1, 36, 576, 6145, 53750, 413570, 2810400, 16662360, 84730800, 361746000, 1262304000, 3480019200, 7264857600, 10922688000, 11249280000, 7620480000, 3048192000, 435456000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s8).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1, 36, 576, 6145, 53750, 413570, 2810400, 16662360, 84730800, 361746000, 1262304000, 3480019200, 7264857600, 10922688000, 11249280000, 7620480000, 3048192000, 435456000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : ((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) = evalPoly [0, 0, 0, 3, 105, 1620, 16710, 142920, 1081080, 7207200, 41698800, 205286400, 827366400, 2482099200, 4898880000, 6695136000, 7163251200, 2982873600] y / evalPoly [1, 36, 576, 6145, 53750, 413570, 2810400, 16662360, 84730800, 361746000, 1262304000, 3480019200, 7264857600, 10922688000, 11249280000, 7620480000, 3048192000, 435456000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s9).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s9_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s12_d : evalPoly [0, 0, 0, 0, 0, 0, 2304] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : expHalf2Fn ((1 / y)) = evalPoly [1, -12, 84, -384, 1152, -2304, 2304] y / evalPoly [0, 0, 0, 0, 0, 0, 2304] y := by
    refine (congrArg expHalf2Fn s11).trans ?_
    exact rat_comp_eq (P := [2304, -2304, 1152, -384, 84, -12, 1]) (Q := [2304]) (deg := 6) (G := [1])
      (hF := fun z hz => expHalf2_rat_eq z hz) (hV := s11_d) (hD := s12_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108, 81] y := by unfold Delta3; simp [evalPoly]; ring
  have s14_d : evalPoly [0, 0, 0, 0, 768, 9216, 41472, 82944, 62208] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : (expHalf2Fn ((1 / y)) * (Delta3 y)) = evalPoly [1, -2, -9, 132, -420, -1152, 10368, -39168, 62208] y / evalPoly [0, 0, 0, 0, 768, 9216, 41472, 82944, 62208] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s12 s13).trans ?_
    exact rat_mul_eq (G := [0, 0, 3]) (hD1 := s12_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s15 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s16_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 589824, 14155776, 148635648, 891813888, 3344302080, 8026324992, 12039487488, 10319560704, 3869835264] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y))) = evalPoly [1, -4, -14, 300, -1287, -3000, 50328, -209952, -33264, 4161024, -18842112, 25436160, 145483776, -955514880, 2824077312, -4873125888, 3869835264] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 589824, 14155776, 148635648, 891813888, 3344302080, 8026324992, 12039487488, 10319560704, 3869835264] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s14 s14).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s14_d) (hD2 := s14_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296, 1783627776, 6688604160, 16052649984, 24078974976, 20639121408, 7739670528] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))) = evalPoly [1, -4, -14, 300, -1287, -3000, 50328, -209952, -33264, 4161024, -18842112, 25436160, 145483776, -955514880, 2824077312, -4873125888, 3869835264] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296, 1783627776, 6688604160, 16052649984, 24078974976, 20639121408, 7739670528] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s15 s16).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s15_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296, 1783627776, 6688604160, 16052649984, 24078974976, 20639121408, 7739670528] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y))))) = evalPoly [1, -4, -14, 300, 249, 12360, 82584, -173088, 800784, 3856896, -38209536, 7575552, 135696384, -1481048064, 2776301568, 573308928, 11609505792] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296, 1783627776, 6688604160, 16052649984, 24078974976, 20639121408, 7739670528] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s14 s17).trans ?_
    exact rat_add_eq (G := [0, 0, 0, 0, 768, 9216, 41472, 82944, 62208]) (hD1 := s14_d) (hD2 := s17_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s20_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s20 : (3 * y) = evalPoly [0, 3] y / evalPoly [1] y := by simp [evalPoly]; ring
  have s21_d : evalPoly [80, 600, 1620, 1890, 810] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s21 : logUb2 ((3 * y)) = evalPoly [0, 240, 1440, 2880, 2160, 243] y / evalPoly [80, 600, 1620, 1890, 810] y := by
    refine (congrArg logUb2 s20).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210, 30]) (deg := 5) (G := [3])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s20_d) (hD := s21_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s22_d : evalPoly [80, 680, 2300, 4110, 4320, 2700, 810] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s22 : ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y))) = evalPoly [0, 0, 0, 240, 1440, 2880, 2160, 243] y / evalPoly [80, 680, 2300, 4110, 4320, 2700, 810] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s19 s21).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s19_d) (hD2 := s21_d) (hD := s22_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s23_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s23 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s24_d : evalPoly [1, 2, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s24 : (rOfY y ^ 2) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [1, 2, 1] y := by
    rw [eq_div_iff s24_d]; unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1]; ring
  have s25_d : evalPoly [240, 2400, 10800, 28800, 51000, 65280, 67200, 62400, 53340, 39240, 25140, 15600, 8910, 4080, 1800, 840, 240, 60, 30] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s25 : logUb2 ((rOfY y ^ 2)) = evalPoly [0, 0, 0, 0, 240, 1920, 6720, 13440, 17280, 16320, 13920, 11520, 7760, 4160, 2400, 1280, 400, 160, 80, 0, 3] y / evalPoly [240, 2400, 10800, 28800, 51000, 65280, 67200, 62400, 53340, 39240, 25140, 15600, 8910, 4080, 1800, 840, 240, 60, 30] y := by
    refine (congrArg logUb2 s24).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210, 30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s24_d) (hD := s25_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s26_d : evalPoly [480, 4800, 21600, 57600, 102000, 130560, 134400, 124800, 106680, 78480, 50280, 31200, 17820, 8160, 3600, 1680, 480, 120, 60] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s26 : ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2))) = evalPoly [0, 0, 0, 0, 240, 1920, 6720, 13440, 17280, 16320, 13920, 11520, 7760, 4160, 2400, 1280, 400, 160, 80, 0, 3] y / evalPoly [480, 4800, 21600, 57600, 102000, 130560, 134400, 124800, 106680, 78480, 50280, 31200, 17820, 8160, 3600, 1680, 480, 120, 60] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s23 s25).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s23_d) (hD2 := s25_d) (hD := s26_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s27_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 70778880, 1995964416, 36041785344, 479508037632, 5120557056000, 46417426513920, 369270269411328, 2617572225318912, 16580710271287296, 93500225856995328, 466185446288916480, 2038390773114470400, 7746701922167685120, 25345113540714823680, 70660275991168942080, 166017622596334387200, 324742379193866649600, 521615316761129779200, 676999028208461414400, 696027158867135692800, 552050761370959872000, 324733294425931776000, 132377343355256832000, 32579431037927424000, 3370285969440768000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s27 : (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) + ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))))) = evalPoly [1, 32, 418, 3637, 32155, 306664, 2918088, 27205181, 234280710, 1840463802, 13376466144, 88299816696, 517102420176, 2656013350320, 11776874086656, 43865450422272, 131164052371200, 284096450366208, 330579701093376, 369351389666304, 10365636609423360, 119460800994969600, 823665046195814400, 4135290017597521920, 16283959498401546240, 51790748939499110400, 133359935635036569600, 274786573148592537600, 447264566729087385600, 566429290119718502400, 539249453641079193600, 362912416305197875200, 152642748064097894400, 28141887844830412800] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 70778880, 1995964416, 36041785344, 479508037632, 5120557056000, 46417426513920, 369270269411328, 2617572225318912, 16580710271287296, 93500225856995328, 466185446288916480, 2038390773114470400, 7746701922167685120, 25345113540714823680, 70660275991168942080, 166017622596334387200, 324742379193866649600, 521615316761129779200, 676999028208461414400, 696027158867135692800, 552050761370959872000, 324733294425931776000, 132377343355256832000, 32579431037927424000, 3370285969440768000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s10 s18).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s10_d) (hD2 := s18_d) (hD := s27_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s28_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 47185920, 3043491840, 92897280000, 1820214558720, 26216308408320, 301134466252800, 2912730141818880, 24573231539159040, 184395517868113920, 1240360736729333760, 7481132870318161920, 40307622529481441280, 192932468124596305920, 815271017036013895680, 3021511431608687001600, 9755323750331154432000, 27248539997749424947200, 65372732080706971238400, 133682136285159279820800, 231063539578190954496000, 334377268148885520384000, 400574724429959921664000, 391680670526078976000000, 306764458748100476928000, 187335941325544488960000, 85579986479024701440000, 27274039207699415040000, 5308200401869209600000, 454988605874503680000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s28 : ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) + ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) = evalPoly [40, 1460, 22750, 229495, 2058040, 19092880, 181095885, 1700603285, 15097444380, 123528420630, 933270621255, 6468168138390, 40429395703350, 224709240420720, 1095891732639720, 4595213351289168, 15951566218999248, 41615873631136512, 50347005751180800, -232970995389461760, -1999698909573655296, -8336926326533262336, -20571592176552397824, -5994609265521100800, 232814173886211962880, 1413844140572599173120, 5402694505206005268480, 15576118382794576527360, 35478208893517443072000, 65020857076680700723200, 96725759523669776793600, 116531224317921853440000, 111553612027691375001600, 81338622015065554944000, 41719256507656175616000, 12813827255813799936000, 1448380395367170048000, -136496581762351104000] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 47185920, 3043491840, 92897280000, 1820214558720, 26216308408320, 301134466252800, 2912730141818880, 24573231539159040, 184395517868113920, 1240360736729333760, 7481132870318161920, 40307622529481441280, 192932468124596305920, 815271017036013895680, 3021511431608687001600, 9755323750331154432000, 27248539997749424947200, 65372732080706971238400, 133682136285159279820800, 231063539578190954496000, 334377268148885520384000, 400574724429959921664000, 391680670526078976000000, 306764458748100476928000, 187335941325544488960000, 85579986479024701440000, 27274039207699415040000, 5308200401869209600000, 454988605874503680000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s27 s22).trans ?_
    exact rat_sub_eq (G := [2, 8, 8, 6]) (hD1 := s27_d) (hD2 := s22_d) (hD := s28_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s29_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 377487360, 28122808320, 1003644518400, 23134454415360, 391792620994560, 5256115645317120, 58742529148846080, 566483752381317120, 4827437620175831040, 36890362873255034880, 254720200219573616640, 1593346198194428313600, 9026167368224011714560, 46220928951607268474880, 213431483755056660480000, 886487861810578707578880, 3304213384654919679344640, 11029532942194982942146560, 32915560661782359293952000, 87704822324751930851328000, 208460273737075229231677440, 441775611416756807056097280, 834838399084225842366382080, 1407903569587047123550863360, 2122482610049450171575173120, 2868234270960227752142438400, 3488246843311490914436382720, 3837466218609870773295513600, 3841353062023454245052743680, 3519639253264732171305615360, 2966799674390303783143342080, 2309047155661046489119457280, 1663109393906975579121254400, 1110189766051586041085952000, 687564320679002164160102400, 395145425792094616682496000, 210455834531699368053964800, 103598183596730212417536000, 46979345872225828601856000, 19540656207980667076608000, 7393625963100232482816000, 2510119805558055763968000, 752617155549997301760000, 195333349073863311360000, 41530348858433863680000, 6218177613618216960000, 454988605874503680000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s29 : (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) + ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) = evalPoly [320, 14880, 313200, 4219960, 44483520, 424413480, 3979348640, 37384651380, 344403618280, 3019592375680, 24770636614120, 188703350887170, 1325268650788040, 8503565450426070, 49400484937725420, 257468053577289869, 1190478682329790674, 4799767013769026446, 16319189232863336495, 43024358533770218305, 61635451331293654730, -158080122155819997655, -1648055045922191859025, -7353766603267539001576, -20935780352636555202167, -26851633733470906813207, 105118764458678385429144, 927010713498438548768268, 4136981086737154217515155, 13787645171908898576622114, 37412392932034992654835158, 85487319621961169198681472, 167355492351371487444924936, 283717771524050443793329392, 419772659491697003576205264, 545554995081573517596857088, 626827486723052676796781568, 641513629973136221697680640, 590271589548390245000649984, 493349495283171154820938752, 377713338035472552204887040, 265815228305719184742475776, 171857120917452389982812160, 102179637812465612739624960, 56163429966137950906122240, 28570745358328300681789440, 13291093920906982211420160, 5593024232353547904614400, 2155272215936568931123200, 758892660583310032896000, 224264693120260217241600, 52382540173674125721600, 12191408772184276992000, 2048712583673806848000, -794966203041841152000, -401906601855811584000, -22749430293725184000] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 377487360, 28122808320, 1003644518400, 23134454415360, 391792620994560, 5256115645317120, 58742529148846080, 566483752381317120, 4827437620175831040, 36890362873255034880, 254720200219573616640, 1593346198194428313600, 9026167368224011714560, 46220928951607268474880, 213431483755056660480000, 886487861810578707578880, 3304213384654919679344640, 11029532942194982942146560, 32915560661782359293952000, 87704822324751930851328000, 208460273737075229231677440, 441775611416756807056097280, 834838399084225842366382080, 1407903569587047123550863360, 2122482610049450171575173120, 2868234270960227752142438400, 3488246843311490914436382720, 3837466218609870773295513600, 3841353062023454245052743680, 3519639253264732171305615360, 2966799674390303783143342080, 2309047155661046489119457280, 1663109393906975579121254400, 1110189766051586041085952000, 687564320679002164160102400, 395145425792094616682496000, 210455834531699368053964800, 103598183596730212417536000, 46979345872225828601856000, 19540656207980667076608000, 7393625963100232482816000, 2510119805558055763968000, 752617155549997301760000, 195333349073863311360000, 41530348858433863680000, 6218177613618216960000, 454988605874503680000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s28 s26).trans ?_
    exact rat_sub_eq (G := [60]) (hD1 := s28_d) (hD2 := s26_d) (hD := s29_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s29

private def sur_lem_eodd_N : List ℤ := [-1, 3, -6, 6]
private def sur_lem_eodd_D : List ℤ := [0, 0, 0, 6]
private lemma sur_lem_eodd_eq {y : ℝ} (hy : 2 ≤ y) :
    expOdd3Fn ((1 / y)) = evalPoly sur_lem_eodd_N y / evalPoly sur_lem_eodd_D y := by
  have s1_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s2_d : evalPoly [0, 0, 0, 6] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : expOdd3Fn ((1 / y)) = evalPoly [-1, 3, -6, 6] y / evalPoly [0, 0, 0, 6] y := by
    refine (congrArg expOdd3Fn s1).trans ?_
    exact rat_comp_eq (P := [6, -6, 3, -1]) (Q := [6]) (deg := 3) (G := [1])
      (hF := fun z hz => expOdd3_rat_eq z hz) (hV := s1_d) (hD := s2_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s2

private def sur_2_hi_N : List ℤ := [-15000, -607500, -11478750, -136520625, -1169534061, -7800805408, -42063389463, -184377404756, -650347496535, -1824655516684, -4019916486817, -6760265212332, -8078156367669, -5361198747660, 1998445031793, 10477292929614, 14570303868459, 12456647737848, 7682662460835, 4293581432013, 2662337646054, 1450393844364, 492605771778, 75331761750]
private def sur_2_hi_D : List ℤ := [0, 0, 0, 0, 480000, 19440000, 367320000, 4299540000, 34914180000, 208756320000, 952089660000, 3386336280000, 9525059460000, 21366821520000, 38385224460000, 55256392080000, 63537642540000, 57913159680000, 41259898260000, 22440981960000, 8964819180000, 2465886240000, 414523980000, 31886460000]
private lemma sur_2_hi_eq {y : ℝ} (hy : 2 ≤ y) :
    ((((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) = evalPoly sur_2_hi_N y / evalPoly sur_2_hi_D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (3 : ℝ) = evalPoly [3] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [0, 0, 0, 0, 180000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : yeSmall4Fn ((1 / y)) = evalPoly [1875, -2500, 15000, -90000, -76086, 180000] y / evalPoly [0, 0, 0, 0, 180000] y := by
    refine (congrArg yeSmall4Fn s3).trans ?_
    exact rat_comp_eq (P := [180000, -76086, -90000, 15000, -2500, 1875]) (Q := [0, 180000]) (deg := 5) (G := [1])
      (hF := fun z hz => yeSmall4_rat_eq z hz) (hV := s3_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [0, 0, 0, 0, 180000, 180000, 180000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y))) = evalPoly [-1875, 625, -14375, 77500, 151086, -13914, -103914] y / evalPoly [0, 0, 0, 0, 180000, 180000, 180000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 0, 0, 60000, 60000, 60000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) = evalPoly [-1875, 625, -14375, 77500, 151086, -13914, -103914] y / evalPoly [0, 0, 0, 0, 60000, 60000, 60000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_mul_eq (G := [3]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336, 12754584] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) = evalPoly [-1, -18, -90, 71, -180, -26622, -190242, -610092, -1251315, -2228472, -2186028, 408969, 3149496, 25771608, 18423288, 23383404] y / evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336, 12754584] y := helper_2_hi_z3_eq hy
  have s8_d : evalPoly [0, 0, 1, 2, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2) = evalPoly [-1, -2, 0, 2] y / evalPoly [0, 0, 1, 2, 1] y := by
    rw [eq_div_iff s8_d]; unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    have hy0 : (y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1, hy0]; ring
  have s9_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s9 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s10_d : evalPoly [0, 0, 2, 4, 2] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2)) = evalPoly [-1, -2, 0, 2] y / evalPoly [0, 0, 2, 4, 2] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s9 s8).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s9_d) (hD2 := s8_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (2 - y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [2, 2, 1] y / evalPoly [1, 1, 1] y := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    simp [evalPoly]; field_simp [hq]; ring
  have s12_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s12 : (6931 / 10000 : ℝ) = evalPoly [6931] y / evalPoly [10000] y := by simp [evalPoly]
  have s13_d : evalPoly [2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : ((y - 2) / 2) = evalPoly [-2, 1] y / evalPoly [2] y := by simp [evalPoly]; ring
  have s14_d : evalPoly [24, 36, 18, 3] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : logLb2 (((y - 2) / 2)) = evalPoly [-64, 0, 0, 8] y / evalPoly [24, 36, 18, 3] y := by
    refine (congrArg logLb2 s13).trans ?_
    exact rat_comp_eq (P := [0, 24, 24, 8]) (Q := [24, 36, 18, 3]) (deg := 3) (G := [1])
      (hF := fun z hz => logLb2_rat_eq z hz) (hV := s13_d) (hD := s14_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [240000, 360000, 180000, 30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s15 : ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))) = evalPoly [-473656, 249516, 124758, 100793] y / evalPoly [240000, 360000, 180000, 30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s12 s14).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s12_d) (hD2 := s14_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s16_d : evalPoly [240000, 600000, 780000, 570000, 210000, 30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2)))) = evalPoly [-947312, -448280, 274892, 700618, 326344, 100793] y / evalPoly [240000, 600000, 780000, 570000, 210000, 30000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s11 s15).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s11_d) (hD2 := s15_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [0, 3] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : (1 / (3 * y)) = evalPoly [1] y / evalPoly [0, 3] y := by simp [evalPoly]; ring
  have s18_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s19_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s19 : (10987 / 10000 : ℝ) = evalPoly [10987] y / evalPoly [10000] y := by simp [evalPoly]
  have s20_d : evalPoly [0, 30000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s20 : ((10987 / 10000 : ℝ) + (1 / (3 * y))) = evalPoly [10000, 32961] y / evalPoly [0, 30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s19 s17).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s19_d) (hD2 := s17_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s21_d : evalPoly [30000, 30000, 30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s21 : ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y)))) = evalPoly [0, 10000, 32961] y / evalPoly [30000, 30000, 30000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s18 s20).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s18_d) (hD2 := s20_d) (hD := s21_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s22_d : evalPoly [0, 0, 0, 0, 60000, 2220000, 37860000, 394200000, 2797740000, 14309460000, 54368820000, 155889360000, 339203700000, 558603540000, 688511340000, 621195480000, 393266340000, 159432300000, 31886460000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s22 : (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) = evalPoly [-1875, -69375, -1153125, -11478750, -77155789, -370220443, -1236410359, -2143054980, 4071563469, 43988420601, 167653506267, 406059678666, 666475431345, 704304399699, 421517708379, -23479914312, -185316009246, -123774380370, 3234349926] y / evalPoly [0, 0, 0, 0, 60000, 2220000, 37860000, 394200000, 2797740000, 14309460000, 54368820000, 155889360000, 339203700000, 558603540000, 688511340000, 621195480000, 393266340000, 159432300000, 31886460000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s6 s7).trans ?_
    exact rat_add_eq (G := [0, 0, 0, 24]) (hD1 := s6_d) (hD2 := s7_d) (hD := s22_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s23_d : evalPoly [0, 0, 0, 0, 60000, 2340000, 42360000, 472140000, 3624000000, 20299140000, 85785480000, 278936460000, 705351240000, 1392900300000, 2144922120000, 2556821700000, 2324168640000, 1567160460000, 744017400000, 223205220000, 31886460000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s23 : ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2))) = evalPoly [-1875, -73125, -1323750, -15024375, -122416414, -770910771, -3844857034, -14900706141, -42550626850, -79527267441, -51479839062, 221218461801, 899278444944, 1783409561055, 2237376829122, 1739388752145, 635061820509, -156506433174, -270198120060, -85419220518, 3234349926] y / evalPoly [0, 0, 0, 0, 60000, 2340000, 42360000, 472140000, 3624000000, 20299140000, 85785480000, 278936460000, 705351240000, 1392900300000, 2144922120000, 2556821700000, 2324168640000, 1567160460000, 744017400000, 223205220000, 31886460000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s22 s10).trans ?_
    exact rat_add_eq (G := [0, 0, 2]) (hD1 := s22_d) (hD2 := s10_d) (hD := s23_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s24_d : evalPoly [0, 0, 0, 0, 480000, 19440000, 367320000, 4299540000, 34914180000, 208756320000, 952089660000, 3386336280000, 9525059460000, 21366821520000, 38385224460000, 55256392080000, 63537642540000, 57913159680000, 41259898260000, 22440981960000, 8964819180000, 2465886240000, 414523980000, 31886460000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s24 : (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) = evalPoly [-15000, -607500, -11478750, -136520625, -1169534061, -7800645408, -42056542087, -184240613404, -648654380779, -1810123459194, -3928196010497, -6319793957358, -6435508429521, -548730449946, 13130785464633, 30803285823084, 43704614016351, 44885756854782, 35232437614707, 21697185121623, 10521536340834, 3831771399426, 923638435002, 110365415352] y / evalPoly [0, 0, 0, 0, 480000, 19440000, 367320000, 4299540000, 34914180000, 208756320000, 952089660000, 3386336280000, 9525059460000, 21366821520000, 38385224460000, 55256392080000, 63537642540000, 57913159680000, 41259898260000, 22440981960000, 8964819180000, 2465886240000, 414523980000, 31886460000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s23 s16).trans ?_
    exact rat_add_eq (G := [30000, 30000, 30000]) (hD1 := s23_d) (hD2 := s16_d) (hD := s24_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s25_d : evalPoly [0, 0, 0, 0, 480000, 19440000, 367320000, 4299540000, 34914180000, 208756320000, 952089660000, 3386336280000, 9525059460000, 21366821520000, 38385224460000, 55256392080000, 63537642540000, 57913159680000, 41259898260000, 22440981960000, 8964819180000, 2465886240000, 414523980000, 31886460000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s25 : ((((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) = evalPoly [-15000, -607500, -11478750, -136520625, -1169534061, -7800805408, -42063389463, -184377404756, -650347496535, -1824655516684, -4019916486817, -6760265212332, -8078156367669, -5361198747660, 1998445031793, 10477292929614, 14570303868459, 12456647737848, 7682662460835, 4293581432013, 2662337646054, 1450393844364, 492605771778, 75331761750] y / evalPoly [0, 0, 0, 0, 480000, 19440000, 367320000, 4299540000, 34914180000, 208756320000, 952089660000, 3386336280000, 9525059460000, 21366821520000, 38385224460000, 55256392080000, 63537642540000, 57913159680000, 41259898260000, 22440981960000, 8964819180000, 2465886240000, 414523980000, 31886460000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s24 s21).trans ?_
    exact rat_sub_eq (G := [30000, 30000, 30000]) (hD1 := s24_d) (hD2 := s21_d) (hD := s25_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s25

private def sur_2_far_N : List ℤ := [-22500, -247500, -718113, 1567031, 13750296, 31942242, 34507359, 12811779, 2288574]
private def sur_2_far_D : List ℤ := [0, 0, 30000, 390000, 2010000, 5220000, 7290000, 5670000, 2430000]
private lemma sur_2_far_eq {y : ℝ} (hy : 16 ≤ y) :
    (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((1 - 1 / y) * (Delta3 y))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) = evalPoly sur_2_far_N y / evalPoly sur_2_far_D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (3 : ℝ) = evalPoly [3] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [0, 0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : yeSmall2Fn ((1 / y)) = evalPoly [2500, -5000, -4227, 10000] y / evalPoly [0, 0, 10000] y := by
    refine (congrArg yeSmall2Fn s3).trans ?_
    exact rat_comp_eq (P := [10000, -4227, -5000, 2500]) (Q := [0, 10000]) (deg := 3) (G := [1])
      (hF := fun z hz => yeSmall2_rat_eq z hz) (hV := s3_d) (hD := s4_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [0, 0, 10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y))) = evalPoly [-2500, 2500, 6727, -773, -5773] y / evalPoly [0, 0, 10000, 10000, 10000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) = evalPoly [-7500, 7500, 20181, -2319, -17319] y / evalPoly [0, 0, 10000, 10000, 10000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (1 - 1 / y) = evalPoly [-1, 1] y / evalPoly [0, 1] y := by
    have hy0 : (y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [hy0]; ring
  have s8_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108, 81] y := by unfold Delta3; simp [evalPoly]; ring
  have s9_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((1 - 1 / y) * (Delta3 y)) = evalPoly [0, -3, -27, -51, 81] y / evalPoly [1, 12, 54, 108, 81] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s8).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s7_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : (2 - y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [2, 2, 1] y / evalPoly [1, 1, 1] y := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    simp [evalPoly]; field_simp [hq]; ring
  have s11_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s11 : (27724 / 10000 : ℝ) = evalPoly [27724] y / evalPoly [10000] y := by simp [evalPoly]
  have s12_d : evalPoly [2500, 2500, 2500] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : ((2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000 : ℝ)) = evalPoly [13862, 13862, 6931] y / evalPoly [2500, 2500, 2500] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s10 s11).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s10_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [0, 3] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : (1 / (3 * y)) = evalPoly [1] y / evalPoly [0, 3] y := by simp [evalPoly]; ring
  have s14_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1, 1] y := by simp [evalPoly]; ring
  have s15_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s15 : (10987 / 10000 : ℝ) = evalPoly [10987] y / evalPoly [10000] y := by simp [evalPoly]
  have s16_d : evalPoly [0, 30000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : ((10987 / 10000 : ℝ) + (1 / (3 * y))) = evalPoly [10000, 32961] y / evalPoly [0, 30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s15 s13).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s15_d) (hD2 := s13_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [30000, 30000, 30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y)))) = evalPoly [0, 10000, 32961] y / evalPoly [30000, 30000, 30000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s14 s16).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s14_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [0, 0, 10000, 130000, 670000, 1740000, 2430000, 1890000, 810000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((1 - 1 / y) * (Delta3 y))) = evalPoly [-7500, -82500, -294819, -195147, 947127, 1643994, 478983, -1758291, -592839] y / evalPoly [0, 0, 10000, 130000, 670000, 1740000, 2430000, 1890000, 810000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s6 s9).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s6_d) (hD2 := s9_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [0, 0, 10000, 130000, 670000, 1740000, 2430000, 1890000, 810000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((1 - 1 / y) * (Delta3 y))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000 : ℝ))) = evalPoly [-7500, -82500, -239371, 525677, 4634419, 10959258, 12455751, 5727189, 1652805] y / evalPoly [0, 0, 10000, 130000, 670000, 1740000, 2430000, 1890000, 810000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s18 s12).trans ?_
    exact rat_add_eq (G := [2500, 2500, 2500]) (hD1 := s18_d) (hD2 := s12_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s20_d : evalPoly [0, 0, 30000, 390000, 2010000, 5220000, 7290000, 5670000, 2430000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s20 : (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((1 - 1 / y) * (Delta3 y))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) = evalPoly [-22500, -247500, -718113, 1567031, 13750296, 31942242, 34507359, 12811779, 2288574] y / evalPoly [0, 0, 30000, 390000, 2010000, 5220000, 7290000, 5670000, 2430000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s19 s17).trans ?_
    exact rat_sub_eq (G := [10000, 10000, 10000]) (hD1 := s19_d) (hD2 := s17_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s20

private def sur_lem_yR4_N : List ℤ := [0, -12, 75, -212, 354, -348, 93, 304, -580, 564, -331, 100, 2, -12, 3]
private def sur_lem_yR4_D : List ℤ := [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12]
private lemma sur_lem_yR4_eq {v : ℝ} (hv : 1 < v) :
    ((yOfV v) - padeR4 ((s0OfV v))) = evalPoly sur_lem_yR4_N v / evalPoly sur_lem_yR4_D v := by
  have s1_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s2 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s3_d : evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s3 : padeR4 ((s0OfV v)) = evalPoly [-3, 40, -118, 212, -257, 152, 60, -304, 427, -384, 250, -100, 25] v / evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12] v := by
    refine (congrArg padeR4 s2).trans ?_
    exact rat_comp_eq (P := [50, 58, 15, 1]) (Q := [24, 96, 72, 16, 1]) (deg := 4) (G := [2])
      (hF := fun z hz => padeR4_rat_eq z hz) (hV := s2_d) (hD := s3_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s4 : ((yOfV v) - padeR4 ((s0OfV v))) = evalPoly [0, -12, 75, -212, 354, -348, 93, 304, -580, 564, -331, 100, 2, -12, 3] v / evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s3).trans ?_
    exact rat_sub_eq (G := [4]) (hD1 := s1_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s4

private def sur_lem_yR5_N : List ℤ := [12, -48, -67, 899, -3085, 6437, -9235, 8979, -4645, -1851, 6847, -7903, 5617, -2505, 535, 73, -75, 15]
private def sur_lem_yR5_D : List ℤ := [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60]
private lemma sur_lem_yR5_eq {v : ℝ} (hv : 1 < v) :
    ((yOfV v) - padeR5 ((s0OfV v))) = evalPoly sur_lem_yR5_N v / evalPoly sur_lem_yR5_D v := by
  have s1_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s2 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s3_d : evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s3 : padeR5 ((s0OfV v)) = evalPoly [-25, -27, 505, -1749, 3935, -6227, 7185, -5789, 2045, 2151, -4957, 5353, -3907, 2055, -685, 137] v / evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v := by
    refine (congrArg padeR5 s2).trans ?_
    exact rat_comp_eq (P := [274, 444, 177, 24, 1]) (Q := [120, 600, 600, 200, 25, 1]) (deg := 5) (G := [2])
      (hF := fun z hz => padeR5_rat_eq z hz) (hV := s2_d) (hD := s3_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s4 : ((yOfV v) - padeR5 ((s0OfV v))) = evalPoly [12, -48, -67, 899, -3085, 6437, -9235, 8979, -4645, -1851, 6847, -7903, 5617, -2505, 535, 73, -75, 15] v / evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s3).trans ?_
    exact rat_sub_eq (G := [4]) (hD1 := s1_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s4

private def sur_3_lo_N : List ℤ := [558429, 40588474, -552925891, 3573113100, -15895594715, 55145369590, -157862710139, 385320306440, -818617422621, 1533831549646, -2554824073597, 3795033072860, -5016215173741, 5838708132066, -5824582972493, 4622515077728, -2124044888766, -1439420004636, 5514524299266, -9366960236328, 12295866238578, -13836630993924, 13873758656562, -12628828648656, 10544824443078, -8126639530308, 5802339477510, -3846067942824, 2368501656390, -1354395878748, 717829025670, -351403915680, 158034587985, -64768938750, 23904980145, -7801781220, 2183340825, -491697810, 72696825, 2927880, -7495065, 3835350, -1485945, 477900, -118665, 20250, -2025]
private def sur_3_lo_D : List ℤ := [49027680, -430297920, 613228320, -1143797760, 1260982080, -3356760960, 10583167680, -27007150080, 58166208480, -97851408960, 135725473440, -131387719680, 36765792000, 219391895040, -682379278080, 1365074534400, -2201410232640, 3064493761920, -3779568953280, 4190971760640, -4205792177280, 3834735655680, -3178051493760, 2390887895040, -1624772001600, 988460737920, -528071486400, 237549404160, -79156742400, 7553779200, 16227129600, -18308505600, 13412671200, -7986254400, 4122122400, -1870387200, 753364800, -265161600, 81259200, -20736000, 4341600, -648000, 64800]
private lemma sur_3_lo_eq {v : ℝ} (hv : 1 < v) :
    (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v)))))) - ((1 / 2 : ℝ) * (rOfY (yOfV v) ^ 2))) = evalPoly sur_3_lo_N v / evalPoly sur_3_lo_D v := by
  have s1_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by unfold yOfV; simp [evalPoly]; ring
  have s3_d : evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : logUb2 ((2 * yOfV v)) = evalPoly [-1123, 0, -625, 0, 930, 0, 670, 0, 145, 0, 3] v / evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v := by
    refine (congrArg logUb2 s2).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210, 30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s2_d) (hD := s3_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : ((2 * yOfV v) - logUb2 ((2 * yOfV v))) = evalPoly [313, 0, -185, 0, -390, 0, 110, 0, 125, 0, 27] v / evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s3).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s1_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : (rrOfV v) = evalPoly [1, 0, -2, 0, 1] v / evalPoly [13, 0, 2, 0, 1] v := by unfold rrOfV; simp [evalPoly]; ring
  have s6_d : evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0, 4140, 0, 720, 0, 60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : (((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) = evalPoly [313, 0, -811, 0, 293, 0, 705, 0, -485, 0, -113, 0, 71, 0, 27] v / evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0, 4140, 0, 720, 0, 60] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s5).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s7 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s8_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s8 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s9_d : evalPoly [97, 54, 21, -156, 540, -1140, 2340, -4140, 6390, -8520, 9990, -10260, 9180, -7020, 4500, -2340, 945, -270, 45] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s9 : expNegUb6Fn ((s0OfV v)) = evalPoly [45, -270, 945, -2520, 5400, -9720, 15120, -20520, 24570, -26100, 24570, -20520, 15120, -9720, 5400, -2520, 945, -270, 45] v / evalPoly [97, 54, 21, -156, 540, -1140, 2340, -4140, 6390, -8520, 9990, -10260, 9180, -7020, 4500, -2340, 945, -270, 45] v := by
    refine (congrArg expNegUb6Fn s8).trans ?_
    exact rat_comp_eq (P := [720]) (Q := [720, 720, 360, 120, 30, 6, 1]) (deg := 6) (G := [16])
      (hF := fun z hz => expNegUb6_rat_eq z hz) (hV := s8_d) (hD := s9_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by unfold yOfV; simp [evalPoly]; ring
  have s11_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s11 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s12_d : evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s12 : padeR4 ((s0OfV v)) = evalPoly [-3, 40, -118, 212, -257, 152, 60, -304, 427, -384, 250, -100, 25] v / evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12] v := by
    refine (congrArg padeR4 s11).trans ?_
    exact rat_comp_eq (P := [50, 58, 15, 1]) (Q := [24, 96, 72, 16, 1]) (deg := 4) (G := [2])
      (hF := fun z hz => padeR4_rat_eq z hz) (hV := s11_d) (hD := s12_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s13 : ((yOfV v) - padeR4 ((s0OfV v))) = evalPoly [0, -12, 75, -212, 354, -348, 93, 304, -580, 564, -331, 100, 2, -12, 3] v / evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s12).trans ?_
    exact rat_sub_eq (G := [4]) (hD1 := s10_d) (hD2 := s12_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [1164, -10216, 12052, -5152, 1980, -51048, 225444, -514944, 882972, -1120584, 929412, 217440, -2811060, 7051320, -12431340, 17768448, -21519900, 22451400, -20189700, 15472800, -9811980, 4797000, -1401300, -259200, 688500, -541080, 283500, -108000, 29700, -5400, 540] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s14 : (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v)))) = evalPoly [0, -540, 6615, -41130, 174285, -565380, 1488555, -3287610, 6209145, -10124460, 14262075, -17160930, 17019225, -12420180, 3142575, 9397710, -22416795, 32720940, -37921995, 37303650, -31925385, 23979060, -15803055, 9068850, -4456485, 1814940, -570375, 110250, 6435, -14940, 6165, -1350, 135] v / evalPoly [1164, -10216, 12052, -5152, 1980, -51048, 225444, -514944, 882972, -1120584, 929412, 217440, -2811060, 7051320, -12431340, 17768448, -21519900, 22451400, -20189700, 15472800, -9811980, 4797000, -1401300, -259200, 688500, -541080, 283500, -108000, 29700, -5400, 540] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s9 s13).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s9_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [582, -5108, 6026, -2576, 990, -25524, 112722, -257472, 441486, -560292, 464706, 108720, -1405530, 3525660, -6215670, 8884224, -10759950, 11225700, -10094850, 7736400, -4905990, 2398500, -700650, -129600, 344250, -270540, 141750, -54000, 14850, -2700, 270] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s15 : ((2 : ℝ) * (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v))))) = evalPoly [0, -540, 6615, -41130, 174285, -565380, 1488555, -3287610, 6209145, -10124460, 14262075, -17160930, 17019225, -12420180, 3142575, 9397710, -22416795, 32720940, -37921995, 37303650, -31925385, 23979060, -15803055, 9068850, -4456485, 1814940, -570375, 110250, 6435, -14940, 6165, -1350, 135] v / evalPoly [582, -5108, 6026, -2576, 990, -25524, 112722, -257472, 441486, -560292, 464706, 108720, -1405530, 3525660, -6215670, 8884224, -10759950, 11225700, -10094850, 7736400, -4905990, 2398500, -700650, -129600, 344250, -270540, 141750, -54000, 14850, -2700, 270] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s14).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s7_d) (hD2 := s14_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s16_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s16 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s17_d : evalPoly [144, 0, 96, 0, 16] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : (rOfY (yOfV v) ^ 2) = evalPoly [1, 0, -4, 0, 6, 0, -4, 0, 1] v / evalPoly [144, 0, 96, 0, 16] v := by
    rw [eq_div_iff s17_d]; unfold rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h3]; ring
  have s18_d : evalPoly [288, 0, 192, 0, 32] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : ((1 / 2 : ℝ) * (rOfY (yOfV v) ^ 2)) = evalPoly [1, 0, -4, 0, 6, 0, -4, 0, 1] v / evalPoly [288, 0, 192, 0, 32] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s16 s17).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s16_d) (hD2 := s17_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [6128460, -53787240, 76653540, -142974720, 157622760, -419595120, 1322895960, -3375893760, 7270776060, -12231426120, 16965684180, -16423464960, 4595724000, 27423986880, -85297409760, 170634316800, -275176279080, 383061720240, -472446119160, 523871470080, -525724022160, 479341956960, -397256436720, 298860986880, -203096500200, 123557592240, -66008935800, 29693675520, -9894592800, 944222400, 2028391200, -2288563200, 1676583900, -998281800, 515265300, -233798400, 94170600, -33145200, 10157400, -2592000, 542700, -81000, 8100] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s19 : ((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v)))))) = evalPoly [91083, 4886798, -68948882, 447014250, -1987452595, 6892350140, -19728605788, 48157418260, -102320831247, 191731589582, -319374147674, 474426072010, -627099538457, 729920865552, -728125033936, 577781865136, -265348196322, -180197849892, 689615894652, -1171070519916, 1536969676626, -1729321032408, 1733800981464, -1578186846792, 1317849749586, -1015817867316, 725484540060, -481038079068, 296306059230, -169435917936, 89755752240, -43884277200, 19692308295, -8043835050, 2955440790, -959292990, 267167025, -60492420, 9771300, -551340, -266355, 109350, -23490, 4050, -405] v / evalPoly [6128460, -53787240, 76653540, -142974720, 157622760, -419595120, 1322895960, -3375893760, 7270776060, -12231426120, 16965684180, -16423464960, 4595724000, 27423986880, -85297409760, 170634316800, -275176279080, 383061720240, -472446119160, 523871470080, -525724022160, 479341956960, -397256436720, 298860986880, -203096500200, 123557592240, -66008935800, 29693675520, -9894592800, 944222400, 2028391200, -2288563200, 1676583900, -998281800, 515265300, -233798400, 94170600, -33145200, 10157400, -2592000, 542700, -81000, 8100] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s15).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s6_d) (hD2 := s15_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s20_d : evalPoly [49027680, -430297920, 613228320, -1143797760, 1260982080, -3356760960, 10583167680, -27007150080, 58166208480, -97851408960, 135725473440, -131387719680, 36765792000, 219391895040, -682379278080, 1365074534400, -2201410232640, 3064493761920, -3779568953280, 4190971760640, -4205792177280, 3834735655680, -3178051493760, 2390887895040, -1624772001600, 988460737920, -528071486400, 237549404160, -79156742400, 7553779200, 16227129600, -18308505600, 13412671200, -7986254400, 4122122400, -1870387200, 753364800, -265161600, 81259200, -20736000, 4341600, -648000, 64800] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s20 : (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v)))))) - ((1 / 2 : ℝ) * (rOfY (yOfV v) ^ 2))) = evalPoly [558429, 40588474, -552925891, 3573113100, -15895594715, 55145369590, -157862710139, 385320306440, -818617422621, 1533831549646, -2554824073597, 3795033072860, -5016215173741, 5838708132066, -5824582972493, 4622515077728, -2124044888766, -1439420004636, 5514524299266, -9366960236328, 12295866238578, -13836630993924, 13873758656562, -12628828648656, 10544824443078, -8126639530308, 5802339477510, -3846067942824, 2368501656390, -1354395878748, 717829025670, -351403915680, 158034587985, -64768938750, 23904980145, -7801781220, 2183340825, -491697810, 72696825, 2927880, -7495065, 3835350, -1485945, 477900, -118665, 20250, -2025] v / evalPoly [49027680, -430297920, 613228320, -1143797760, 1260982080, -3356760960, 10583167680, -27007150080, 58166208480, -97851408960, 135725473440, -131387719680, 36765792000, 219391895040, -682379278080, 1365074534400, -2201410232640, 3064493761920, -3779568953280, 4190971760640, -4205792177280, 3834735655680, -3178051493760, 2390887895040, -1624772001600, 988460737920, -528071486400, 237549404160, -79156742400, 7553779200, 16227129600, -18308505600, 13412671200, -7986254400, 4122122400, -1870387200, 753364800, -265161600, 81259200, -20736000, 4341600, -648000, 64800] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s19 s18).trans ?_
    exact rat_sub_eq (G := [36, 0, 24, 0, 4]) (hD1 := s19_d) (hD2 := s18_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s20

private def sur_3_mid_N : List ℤ := [-2199763636458245767, 26923598344721269331, -150529447328061571179, 450566004483839129319, -118594827147229397597, -6968803696610103297151, 47432897840564335267247, -209500545578876119674603, 735333063966034462736706, -2196601480696810736244074, 5777814399111225258326490, -13656564592052884373667042, 29399447763883039479915070, -58197368933423481134898134, 106681849365532253138028566, -182055102667603658441639470, 290389864447279625942761945, -434229582606209175438994189, 609989610137891784376055573, -805988709145164607940840665, 1002051091988321387392608699, -1171377139072140457161956087, 1284777689956779386884980871, -1316563511208776859972616931, 1250668884556202242148454968, -1085273655632393262148509336, 834453252927080339825500632, -526188287555285481320197304, 197139209520382474033940488, 114448539552350513785257560, -375839160491319190697464408, 565141120594533547892873400, -673766558873071173426384686, 705810617975818277073013574, -674991034855950122131238902, 600307407328582819000917614, -501668756553992323851291578, 396459368824110521988805634, -297535773850652745140630050, 212665230898854947884832426, -145070795385670703110901908, 94597975622276614726643236, -59042831350496291965798276, 35313818535502928289530836, -20264193451657261208337964, 11171297016428654439920924, -5926235332474832294463132, 3031467941831119815983244, -1499172011973756280290342, 719003552150531816261278, -335595010266791625743566, 152981822282048574829222, -68313836601142830745010, 29938456689066954811226, -12880531430135428515386, 5433834094261122554274, -2243172076290186115464, 904526091217230430248, -356128475169401796840, 137151307067862767880, -51862628903902620600, 19339318269959920920, -7125765378868160280, 2587458698606515320, -919037622537843435, 316488035465245575, -105162214767553215, 33883593223672395, -10760868922006665, 3432965988132765, -1101235247418285, 344729711900385, -100224572331870, 25946358016950, -6014275662150, 1406614837950, -398559089250, 124040709450, -30003683850, 3133364850, 829298925, -444891825, 114104025, -26729325, 6477975, -1318275, 184275, -14175]
private def sur_3_mid_D : List ℤ := [2560352157799300800, 15445846250897025600, -61482307734421629120, 239266485949626855360, -793769087401425446400, 2748608239889868203520, -9965673145553222376960, 33373167418374072107520, -102068449766530001370240, 278981689754514930591360, -688242427855122628256640, 1538772859656974296391040, -3139153669532523299650560, 5866609303249393371755520, -10066135462121540415959040, 15856213601251765428003840, -22847468332256057325952320, 29852533022416687994410560, -34681931690342894169673920, 34204236323374687118193600, -24745021095486226052966400, 2883689441141467944069120, 33535201135592694458603520, -84404923444549628125808640, 146764414386925038542922240, -214850337193690225444293120, 280932790378072809987571200, -336747153289848094115857920, 375182794017510710363381760, -391732878279762246379683840, 385326386445925785621934080, -358324745867566850399232000, 315761425067060197532722560, -264089368631401113477690240, 209827975688359988561884800, -158447130220940543368763520, 113710425609076903847009280, -77515833945291205252930560, 50142543516692212671605760, -30726597153107645121131520, 17791046333653515231018240, -9695839905482344015683840, 4943955601841919240119040, -2335765853899266146584320, 1004831923832795038033920, -379689279602367364454400, 114498498590150021345280, -16938544666526752266240, -10754166035299807624320, 13614252371788726277760, -9959038114685121240960, 6039530981143198289280, -3313271250453218027520, 1709339404386902845440, -845517840412541184000, 405620606987252889600, -189263867448025689600, 85941220072274265600, -37828084938724569600, 16120480651837401600, -6640076471707238400, 2656765792650240000, -1038341042479411200, 400748710002278400, -153370492928654400, 58242550456238400, -21663836608075200, 7800182847172800, -2684195933529600, 888806665152000, -288479040192000, 95090345280000, -32054306256000, 10762987536000, -3383296560000, 956996208000, -242186112000, 60600960000, -17418240000, 5733504000, -1719144000, 394632000, -58968000, 4536000]
private lemma sur_3_mid_eq {v : ℝ} (hv : 1 < v) :
    (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v)))))) - ((1 / 2 : ℝ) * logUb2 ((rOfY (yOfV v) ^ 2)))) = evalPoly sur_3_mid_N v / evalPoly sur_3_mid_D v := by
  have s1_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by unfold yOfV; simp [evalPoly]; ring
  have s3_d : evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : logUb2 ((2 * yOfV v)) = evalPoly [-1123, 0, -625, 0, 930, 0, 670, 0, 145, 0, 3] v / evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v := by
    refine (congrArg logUb2 s2).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210, 30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s2_d) (hD := s3_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : ((2 * yOfV v) - logUb2 ((2 * yOfV v))) = evalPoly [313, 0, -185, 0, -390, 0, 110, 0, 125, 0, 27] v / evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s3).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s1_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : (rrOfV v) = evalPoly [1, 0, -2, 0, 1] v / evalPoly [13, 0, 2, 0, 1] v := by unfold rrOfV; simp [evalPoly]; ring
  have s6_d : evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0, 4140, 0, 720, 0, 60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : (((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) = evalPoly [313, 0, -811, 0, 293, 0, 705, 0, -485, 0, -113, 0, 71, 0, 27] v / evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0, 4140, 0, 720, 0, 60] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s5).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s7 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s8_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s8 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s9_d : evalPoly [167, 44, 404, -1944, 6930, -19628, 48412, -103992, 197421, -334152, 508200, -697200, 864780, -970200, 983640, -898800, 736785, -538020, 346500, -194040, 92610, -36540, 11340, -2520, 315] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s9 : expNegUb8Fn ((s0OfV v)) = evalPoly [315, -2520, 11340, -37800, 101430, -229320, 449820, -778680, 1204245, -1678320, 2119320, -2434320, 2548980, -2434320, 2119320, -1678320, 1204245, -778680, 449820, -229320, 101430, -37800, 11340, -2520, 315] v / evalPoly [167, 44, 404, -1944, 6930, -19628, 48412, -103992, 197421, -334152, 508200, -697200, 864780, -970200, 983640, -898800, 736785, -538020, 346500, -194040, 92610, -36540, 11340, -2520, 315] v := by
    refine (congrArg expNegUb8Fn s8).trans ?_
    exact rat_comp_eq (P := [40320]) (Q := [40320, 40320, 20160, 6720, 1680, 336, 56, 8, 1]) (deg := 8) (G := [128])
      (hF := fun z hz => expNegUb8_rat_eq z hz) (hV := s8_d) (hD := s9_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by unfold yOfV; simp [evalPoly]; ring
  have s11_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s11 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s12_d : evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s12 : padeR5 ((s0OfV v)) = evalPoly [-25, -27, 505, -1749, 3935, -6227, 7185, -5789, 2045, 2151, -4957, 5353, -3907, 2055, -685, 137] v / evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v := by
    refine (congrArg padeR5 s11).trans ?_
    exact rat_comp_eq (P := [274, 444, 177, 24, 1]) (Q := [120, 600, 600, 200, 25, 1]) (deg := 5) (G := [2])
      (hF := fun z hz => padeR5_rat_eq z hz) (hV := s11_d) (hD := s12_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s13 : ((yOfV v) - padeR5 ((s0OfV v))) = evalPoly [12, -48, -67, 899, -3085, 6437, -9235, 8979, -4645, -1851, 6847, -7903, 5617, -2505, 535, 73, -75, 15] v / evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s12).trans ?_
    exact rat_sub_eq (G := [4]) (hD1 := s10_d) (hD2 := s12_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [8684, 52388, -249692, 563212, -1598540, 6111164, -23761636, 77677556, -213687248, 506398096, -1050556400, 1923468080, -3107020400, 4388007600, -5281673040, 5054230800, -2897478360, -1749921480, 8842908600, -17509547160, 26138894040, -32818395960, 35979559560, -34969936680, 30279054960, -23308916400, 15811362000, -9271155600, 4509262800, -1628902800, 238316400, 228690000, -261746100, 166565700, -78378300, 28709100, -8145900, 1719900, -245700, 18900] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s14 : (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v)))) = evalPoly [3780, -45360, 235935, -545895, -965475, 14908635, -78486975, 291323655, -869514345, 2201000445, -4860519300, 9525200580, -16745824620, 26590255020, -38272914540, 49967448300, -59000181660, 62497364580, -58338723870, 46061389710, -27294830010, 5460728490, 15209745390, -30966645150, 39617662770, -40978445130, 36588859020, -28913261580, 20422708740, -12922987140, 7302086820, -3652784100, 1592075520, -587246940, 172566135, -33923295, 342405, 3046995, -1432935, 382095, -61425, 4725] v / evalPoly [8684, 52388, -249692, 563212, -1598540, 6111164, -23761636, 77677556, -213687248, 506398096, -1050556400, 1923468080, -3107020400, 4388007600, -5281673040, 5054230800, -2897478360, -1749921480, 8842908600, -17509547160, 26138894040, -32818395960, 35979559560, -34969936680, 30279054960, -23308916400, 15811362000, -9271155600, 4509262800, -1628902800, 238316400, 228690000, -261746100, 166565700, -78378300, 28709100, -8145900, 1719900, -245700, 18900] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s9 s13).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s9_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [4342, 26194, -124846, 281606, -799270, 3055582, -11880818, 38838778, -106843624, 253199048, -525278200, 961734040, -1553510200, 2194003800, -2640836520, 2527115400, -1448739180, -874960740, 4421454300, -8754773580, 13069447020, -16409197980, 17989779780, -17484968340, 15139527480, -11654458200, 7905681000, -4635577800, 2254631400, -814451400, 119158200, 114345000, -130873050, 83282850, -39189150, 14354550, -4072950, 859950, -122850, 9450] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s15 : ((2 : ℝ) * (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v))))) = evalPoly [3780, -45360, 235935, -545895, -965475, 14908635, -78486975, 291323655, -869514345, 2201000445, -4860519300, 9525200580, -16745824620, 26590255020, -38272914540, 49967448300, -59000181660, 62497364580, -58338723870, 46061389710, -27294830010, 5460728490, 15209745390, -30966645150, 39617662770, -40978445130, 36588859020, -28913261580, 20422708740, -12922987140, 7302086820, -3652784100, 1592075520, -587246940, 172566135, -33923295, 342405, 3046995, -1432935, 382095, -61425, 4725] v / evalPoly [4342, 26194, -124846, 281606, -799270, 3055582, -11880818, 38838778, -106843624, 253199048, -525278200, 961734040, -1553510200, 2194003800, -2640836520, 2527115400, -1448739180, -874960740, 4421454300, -8754773580, 13069447020, -16409197980, 17989779780, -17484968340, 15139527480, -11654458200, 7905681000, -4635577800, 2254631400, -814451400, 119158200, 114345000, -130873050, 83282850, -39189150, 14354550, -4072950, 859950, -122850, 9450] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s14).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s7_d) (hD2 := s14_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s16_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s16 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s17_d : evalPoly [144, 0, 96, 0, 16] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : (rOfY (yOfV v) ^ 2) = evalPoly [1, 0, -4, 0, 6, 0, -4, 0, 1] v / evalPoly [144, 0, 96, 0, 16] v := by
    rw [eq_div_iff s17_d]; unfold rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h3]; ring
  have s18_d : evalPoly [15119773221600, 0, 49180184919360, 0, 73921778484960, 0, 66444699287040, 0, 38930197779840, 0, 15281014321920, 0, 4047376560000, 0, 771462320640, 0, 145466971200, 0, 34135666560, 0, 6033675840, 0, 550679040, 0, 91440000, 0, 24564480, 0, 700800, 0, 7680, 0, 69600, 0, -4800, 0, 480] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s18 : logUb2 ((rOfY (yOfV v) ^ 2)) = evalPoly [104635526403, 0, -146264732220, 0, -140600983750, 0, 149188461220, 0, 161896324295, 0, -45315927472, 0, -95482471880, 0, -20214013040, 0, 18625419830, 0, 11327644600, 0, 2030754588, 0, 82542520, 0, 67844150, 0, 23985040, 0, -472520, 0, -26032, 0, 138695, 0, -16220, 0, 1850, 0, -60, 0, 3] v / evalPoly [15119773221600, 0, 49180184919360, 0, 73921778484960, 0, 66444699287040, 0, 38930197779840, 0, 15281014321920, 0, 4047376560000, 0, 771462320640, 0, 145466971200, 0, 34135666560, 0, 6033675840, 0, 550679040, 0, 91440000, 0, 24564480, 0, 700800, 0, 7680, 0, 69600, 0, -4800, 0, 480] v := by
    refine (congrArg logUb2 s17).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210, 30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s17_d) (hD := s18_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [30239546443200, 0, 98360369838720, 0, 147843556969920, 0, 132889398574080, 0, 77860395559680, 0, 30562028643840, 0, 8094753120000, 0, 1542924641280, 0, 290933942400, 0, 68271333120, 0, 12067351680, 0, 1101358080, 0, 182880000, 0, 49128960, 0, 1401600, 0, 15360, 0, 139200, 0, -9600, 0, 960] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s19 : ((1 / 2 : ℝ) * logUb2 ((rOfY (yOfV v) ^ 2))) = evalPoly [104635526403, 0, -146264732220, 0, -140600983750, 0, 149188461220, 0, 161896324295, 0, -45315927472, 0, -95482471880, 0, -20214013040, 0, 18625419830, 0, 11327644600, 0, 2030754588, 0, 82542520, 0, 67844150, 0, 23985040, 0, -472520, 0, -26032, 0, 138695, 0, -16220, 0, 1850, 0, -60, 0, 3] v / evalPoly [30239546443200, 0, 98360369838720, 0, 147843556969920, 0, 132889398574080, 0, 77860395559680, 0, 30562028643840, 0, 8094753120000, 0, 1542924641280, 0, 290933942400, 0, 68271333120, 0, 12067351680, 0, 1101358080, 0, 182880000, 0, 49128960, 0, 1401600, 0, 15360, 0, 139200, 0, -9600, 0, 960] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s16 s18).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s16_d) (hD2 := s18_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s20_d : evalPoly [45721260, 275822820, -1216151820, 3559391100, -11169273600, 39035952000, -145457574720, 483568354560, -1409928936600, 3604541894520, -8175712097640, 16596266567880, -30297517125600, 49800067853280, -73389346337760, 95794373546400, -107511999307260, 95715482505900, -47129327809380, -47383302327180, 188002472830080, -362871504946560, 548663677267200, -715321057084800, 833814298834800, -884195166423600, 860971412710800, -773823017682000, 643679691249600, -495969790564800, 353751605035200, -232995385224000, 141033552880500, -77775943335300, 38444961422700, -16462277300700, 5583261398400, -984983328000, -512209656000, 723313584000, -537809895000, 315139923000, -158163705000, 69901461000, -27408780000, 9518796000, -2896236000, 759780000, -166414500, 29200500, -3685500, 283500] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s20 : ((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v)))))) = evalPoly [-39123877, 481740161, -2591425030, 6810488822, 4673241151, -143418620779, 842515721784, -3390652604680, 10939650773538, -30024748936234, 72287734851652, -155547912735988, 302854555340354, -538107654415130, 877681529046264, -1319320776032936, 1831848481719121, -2350756351663565, 2784250404743382, -3031227048655286, 3007737601294165, -2673870271304393, 2051117169847536, -1222664407065872, 315070862424140, 533071447411140, -1204944292980360, 1630697268796200, -1796908365833940, 1739553371021700, -1525506271396560, 1230471241449840, -920606195256435, 641995791198615, -418422423086010, 255173566243050, -145608624314055, 77659141042035, -38628187796520, 17859038463000, -7637975758350, 3002020374150, -1074624824700, 345975669900, -98357518350, 23986509750, -4760418600, 676582200, -33968025, -14964075, 5755050, -1219050, 184275, -14175] v / evalPoly [45721260, 275822820, -1216151820, 3559391100, -11169273600, 39035952000, -145457574720, 483568354560, -1409928936600, 3604541894520, -8175712097640, 16596266567880, -30297517125600, 49800067853280, -73389346337760, 95794373546400, -107511999307260, 95715482505900, -47129327809380, -47383302327180, 188002472830080, -362871504946560, 548663677267200, -715321057084800, 833814298834800, -884195166423600, 860971412710800, -773823017682000, 643679691249600, -495969790564800, 353751605035200, -232995385224000, 141033552880500, -77775943335300, 38444961422700, -16462277300700, 5583261398400, -984983328000, -512209656000, 723313584000, -537809895000, 315139923000, -158163705000, 69901461000, -27408780000, 9518796000, -2896236000, 759780000, -166414500, 29200500, -3685500, 283500] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s15).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s6_d) (hD2 := s15_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s21_d : evalPoly [2560352157799300800, 15445846250897025600, -61482307734421629120, 239266485949626855360, -793769087401425446400, 2748608239889868203520, -9965673145553222376960, 33373167418374072107520, -102068449766530001370240, 278981689754514930591360, -688242427855122628256640, 1538772859656974296391040, -3139153669532523299650560, 5866609303249393371755520, -10066135462121540415959040, 15856213601251765428003840, -22847468332256057325952320, 29852533022416687994410560, -34681931690342894169673920, 34204236323374687118193600, -24745021095486226052966400, 2883689441141467944069120, 33535201135592694458603520, -84404923444549628125808640, 146764414386925038542922240, -214850337193690225444293120, 280932790378072809987571200, -336747153289848094115857920, 375182794017510710363381760, -391732878279762246379683840, 385326386445925785621934080, -358324745867566850399232000, 315761425067060197532722560, -264089368631401113477690240, 209827975688359988561884800, -158447130220940543368763520, 113710425609076903847009280, -77515833945291205252930560, 50142543516692212671605760, -30726597153107645121131520, 17791046333653515231018240, -9695839905482344015683840, 4943955601841919240119040, -2335765853899266146584320, 1004831923832795038033920, -379689279602367364454400, 114498498590150021345280, -16938544666526752266240, -10754166035299807624320, 13614252371788726277760, -9959038114685121240960, 6039530981143198289280, -3313271250453218027520, 1709339404386902845440, -845517840412541184000, 405620606987252889600, -189263867448025689600, 85941220072274265600, -37828084938724569600, 16120480651837401600, -6640076471707238400, 2656765792650240000, -1038341042479411200, 400748710002278400, -153370492928654400, 58242550456238400, -21663836608075200, 7800182847172800, -2684195933529600, 888806665152000, -288479040192000, 95090345280000, -32054306256000, 10762987536000, -3383296560000, 956996208000, -242186112000, 60600960000, -17418240000, 5733504000, -1719144000, 394632000, -58968000, 4536000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s21 : (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v)))))) - ((1 / 2 : ℝ) * logUb2 ((rOfY (yOfV v) ^ 2)))) = evalPoly [-2199763636458245767, 26923598344721269331, -150529447328061571179, 450566004483839129319, -118594827147229397597, -6968803696610103297151, 47432897840564335267247, -209500545578876119674603, 735333063966034462736706, -2196601480696810736244074, 5777814399111225258326490, -13656564592052884373667042, 29399447763883039479915070, -58197368933423481134898134, 106681849365532253138028566, -182055102667603658441639470, 290389864447279625942761945, -434229582606209175438994189, 609989610137891784376055573, -805988709145164607940840665, 1002051091988321387392608699, -1171377139072140457161956087, 1284777689956779386884980871, -1316563511208776859972616931, 1250668884556202242148454968, -1085273655632393262148509336, 834453252927080339825500632, -526188287555285481320197304, 197139209520382474033940488, 114448539552350513785257560, -375839160491319190697464408, 565141120594533547892873400, -673766558873071173426384686, 705810617975818277073013574, -674991034855950122131238902, 600307407328582819000917614, -501668756553992323851291578, 396459368824110521988805634, -297535773850652745140630050, 212665230898854947884832426, -145070795385670703110901908, 94597975622276614726643236, -59042831350496291965798276, 35313818535502928289530836, -20264193451657261208337964, 11171297016428654439920924, -5926235332474832294463132, 3031467941831119815983244, -1499172011973756280290342, 719003552150531816261278, -335595010266791625743566, 152981822282048574829222, -68313836601142830745010, 29938456689066954811226, -12880531430135428515386, 5433834094261122554274, -2243172076290186115464, 904526091217230430248, -356128475169401796840, 137151307067862767880, -51862628903902620600, 19339318269959920920, -7125765378868160280, 2587458698606515320, -919037622537843435, 316488035465245575, -105162214767553215, 33883593223672395, -10760868922006665, 3432965988132765, -1101235247418285, 344729711900385, -100224572331870, 25946358016950, -6014275662150, 1406614837950, -398559089250, 124040709450, -30003683850, 3133364850, 829298925, -444891825, 114104025, -26729325, 6477975, -1318275, 184275, -14175] v / evalPoly [2560352157799300800, 15445846250897025600, -61482307734421629120, 239266485949626855360, -793769087401425446400, 2748608239889868203520, -9965673145553222376960, 33373167418374072107520, -102068449766530001370240, 278981689754514930591360, -688242427855122628256640, 1538772859656974296391040, -3139153669532523299650560, 5866609303249393371755520, -10066135462121540415959040, 15856213601251765428003840, -22847468332256057325952320, 29852533022416687994410560, -34681931690342894169673920, 34204236323374687118193600, -24745021095486226052966400, 2883689441141467944069120, 33535201135592694458603520, -84404923444549628125808640, 146764414386925038542922240, -214850337193690225444293120, 280932790378072809987571200, -336747153289848094115857920, 375182794017510710363381760, -391732878279762246379683840, 385326386445925785621934080, -358324745867566850399232000, 315761425067060197532722560, -264089368631401113477690240, 209827975688359988561884800, -158447130220940543368763520, 113710425609076903847009280, -77515833945291205252930560, 50142543516692212671605760, -30726597153107645121131520, 17791046333653515231018240, -9695839905482344015683840, 4943955601841919240119040, -2335765853899266146584320, 1004831923832795038033920, -379689279602367364454400, 114498498590150021345280, -16938544666526752266240, -10754166035299807624320, 13614252371788726277760, -9959038114685121240960, 6039530981143198289280, -3313271250453218027520, 1709339404386902845440, -845517840412541184000, 405620606987252889600, -189263867448025689600, 85941220072274265600, -37828084938724569600, 16120480651837401600, -6640076471707238400, 2656765792650240000, -1038341042479411200, 400748710002278400, -153370492928654400, 58242550456238400, -21663836608075200, 7800182847172800, -2684195933529600, 888806665152000, -288479040192000, 95090345280000, -32054306256000, 10762987536000, -3383296560000, 956996208000, -242186112000, 60600960000, -17418240000, 5733504000, -1719144000, 394632000, -58968000, 4536000] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s20 s19).trans ?_
    exact rat_sub_eq (G := [540, 0, 360, 0, 60]) (hD1 := s20_d) (hD2 := s19_d) (hD := s21_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s21

private def sur_lem_d2_N : List ℤ := [-136, 0, -68, 0, 0, 0, 12]
private def sur_lem_d2_D : List ℤ := [9, 0, 24, 0, 22, 0, 8, 0, 1]
private lemma sur_lem_d2_eq {v : ℝ} (hv : 2 ≤ v) :
    (d2OfV v) = evalPoly sur_lem_d2_N v / evalPoly sur_lem_d2_D v := by
  have s1_d : evalPoly [9, 0, 24, 0, 22, 0, 8, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (d2OfV v) = evalPoly [-136, 0, -68, 0, 0, 0, 12] v / evalPoly [9, 0, 24, 0, 22, 0, 8, 0, 1] v := by
    rw [eq_div_iff s1_d]; unfold d2OfV rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h1 : (v ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h1, h3]; ring
  exact s1

private def sur_3_23_N : List ℤ := [-315214153185964032000, 2048891995708766208000, -8722000810595939328000, 28192392251642691072000, -75285681069596126976000, 173282903451769729137120, -353405366123237653380480, 649320380185976025108048, -1091437584259054057497792, 1691397034510974237575568, -2441021076015367326095232, 3294953584456918622002248, -4188827320574752948978080, 5029792886093489266412070, -5732722566430413246361560, 6215518277893423631036945, -6433764745857668905674620, 6369568597310873901832718, -6047867051040756534527372, 5515915366341124228984078, -4842812117251563728132332, 4098621751314409142296988, -3349721460798051047342900, 2646929493232004050698795, -2025273495912747470003400, 1502137050379150680122820, -1081346246854721448053160, 756262354478939922174020, -514389185298346865585000, 340557435061194937546930, -219659718696567295284640, 138128278630467874889145, -84742015877024780237460, 50752014264689685434090, -29688846198121585985540, 16971427639631021318850, -9484554924340428597060, 5183639777950794342576, -2771450585880744969804, 1449865797112846440171, -742303582553008069104, 371976201404820166376, -182456974514570635760, 87604054011819018080, -41169601768125814160, 18936087075591030250, -8522362211704516600, 3752542588870833643, -1615806273340931812, 680230937894545538, -279774987152855252, 112387254338318578, -44045129081801140, 16834545425555820, -6264851775175500, 2269227049553625, -798105556421640, 272447525589636, -89966457817704, 28716252059476, -8820013028584, 2602014158206, -733101909520, 196390433355, -49645254540, 11709388230, -2548247580, 499844094, -86853276, 12545064, -1401396, 102849]
private def sur_3_23_D : List ℤ := [0, 0, 0, 0, 0, 12313052858826720000, -49252211435306880000, 181659557237392080000, -480377171773033920000, 1106172228576436560000, -2219811901181804160000, 3965778778108399560000, -6488555447875485600000, 9700740595172718630000, -13514932904689755000000, 17549898858180309465000, -21424404937398096780000, 24705583322891811210000, -26960566195210147020000, 28026642955665135330000, -27741103005568807260000, 26291387035821689640000, -23864935737324309300000, 20809075947959114775000, -17471134505608554600000, 14125144669534658700000, -11045139698999457000000, 8336726862427878300000, -6105513428244851400000, 4328503842467590650000, -2982702551113310400000, 1996796896422370425000, -1299474220635130500000, 825264697980052350000, -508698502685597700000, 307657078632994590000, -180021869703471060000, 104016906330346260000, -57866218946939340000, 32026684183492095000, -16955178670246320000, 9007536882933720000, -4539593297286000000, 2318689822754160000, -1112168368789200000, 546813614906010000, -249410240619480000, 118133850764115000, -51160050174420000, 23353904917350000, -9580481059860000, 4214966353470000, -1632548549700000, 691950078720000, -251893370700000, 102762216045000, -34940405160000, 13700093580000, -4313436840000, 1621925100000, -467048520000, 167856390000, -43398000000, 14839515000, -3347100000, 1081170000, -202140000, 60930000, -8460000, 2340000, -180000, 45000]
private lemma sur_3_23_eq {v : ℝ} (hv : 2 ≤ v) :
    (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) + ((2 : ℝ) * logLb3 ((v - 2)))) + ((1 - rrOfV v) * ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5))))) = evalPoly sur_3_23_N v / evalPoly sur_3_23_D v := by
  have s1_d : evalPoly [1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s1 : (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) = evalPoly [-23790100069360687, 64546671461772748, -249811157229222106, 509350827984004684, -1136409729567329114, 1901917195679644028, -3162491013759341194, 4504096255165412380, -6153970938063706533, 7629624894423042600, -8991671401034152332, 9872640596337117480, -10316982245734798948, 10175111944837737640, -9593722623596635772, 8601620287488915560, -7406147203295120103, 6098830789270642500, -4839626143719155902, 3692299485756843460, -2720663909171194758, 1936855297933099380, -1333614280328304702, 890943451987478100, -576283890645163173, 362852545149233520, -221454674230081672, 131845233790050160, -76210224159526648, 43008557831138800, -23621178638983016, 12658912430915696, -6623346460546325, 3374118861034388, -1684751687130550, 815777408435476, -389042552484806, 178829257814180, -81470961060198, 35473135859460, -15436239806295, 6348320365032, -2638638531372, 1021729271016, -405411121508, 147030300392, -55593303644, 18708227240, -6685491669, 2045907420, -694979442, 191502684, -58992282, 13083372, -3934098, 782604, -173151] v / evalPoly [1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000] v := helper_g2_base4_sharp_eq hv
  have s2_d : evalPoly [1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (v - 2) = evalPoly [-2, 1] v / evalPoly [1] v := by simp [evalPoly]; ring
  have s3_d : evalPoly [5] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : ((v ^ 2 - 4) / 5) = evalPoly [-4, 0, 1] v / evalPoly [5] v := by simp [evalPoly]; ring
  have s4_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s4 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s5_d : evalPoly [0, 0, 0, 0, 0, 15] v ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : logLb3 ((v - 2)) = evalPoly [-192, 480, -560, 360, -180, 46] v / evalPoly [0, 0, 0, 0, 0, 15] v := by
    refine (congrArg logLb3 s2).trans ?_
    exact rat_comp_eq (P := [0, 480, 960, 760, 280, 46]) (Q := [480, 1200, 1200, 600, 150, 15]) (deg := 5) (G := [1])
      (hF := fun z hz => logLb3_rat_eq z hz) (hV := s2_d) (hD := s5_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 0, 0, 0, 15] v ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((2 : ℝ) * logLb3 ((v - 2))) = evalPoly [-384, 960, -1120, 720, -360, 92] v / evalPoly [0, 0, 0, 0, 0, 15] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s5).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (1 - rrOfV v) = evalPoly [12, 0, 4] v / evalPoly [13, 0, 2, 0, 1] v := by
    unfold rrOfV; have hd : (v ^ 4 + 2 * v ^ 2 + 13 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [hd]; ring
  have s8_d : evalPoly [10000] v ≠ 0 := by simp [evalPoly]
  have s8 : (16094 / 10000 : ℝ) = evalPoly [16094] v / evalPoly [10000] v := by simp [evalPoly]
  have s9_d : evalPoly [116640, 0, 97200, 0, 32400, 0, 5400, 0, 450, 0, 15] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : logLb3 (((v ^ 2 - 4) / 5)) = evalPoly [-184704, 0, -47520, 0, -3040, 0, 3960, 0, 480, 0, 46] v / evalPoly [116640, 0, 97200, 0, 32400, 0, 5400, 0, 450, 0, 15] v := by
    refine (congrArg logLb3 s3).trans ?_
    exact rat_comp_eq (P := [0, 480, 960, 760, 280, 46]) (Q := [480, 1200, 1200, 600, 150, 15]) (deg := 5) (G := [1])
      (hF := fun z hz => logLb3_rat_eq z hz) (hV := s3_d) (hD := s9_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [116640000, 0, 97200000, 0, 32400000, 0, 5400000, 0, 450000, 0, 15000] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5))) = evalPoly [3016416, 0, 108913680, 0, 49104560, 0, 12650760, 0, 1204230, 0, 70141] v / evalPoly [116640000, 0, 97200000, 0, 32400000, 0, 5400000, 0, 450000, 0, 15000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s8 s9).trans ?_
    exact rat_add_eq (G := [10]) (hD1 := s8_d) (hD2 := s9_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [379080000, 0, 374220000, 0, 183060000, 0, 58050000, 0, 12262500, 0, 1623750, 0, 120000, 0, 3750] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : ((1 - rrOfV v) * ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5)))) = evalPoly [9049248, 0, 329757456, 0, 256227360, 0, 87056840, 0, 16263450, 0, 1414653, 0, 70141] v / evalPoly [379080000, 0, 374220000, 0, 183060000, 0, 58050000, 0, 12262500, 0, 1623750, 0, 120000, 0, 3750] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s10).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s7_d) (hD2 := s10_d) (hD := s11_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [0, 0, 0, 0, 0, 1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s12 : ((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) + ((2 : ℝ) * logLb3 ((v - 2)))) = evalPoly [-40536799535232000, 263489196979008000, -1087875816564768000, 3405990516360432000, -8763977146509816000, 19372769329725571313, -37840691033038547252, 66398956015277681894, -106334068115227099316, 156619664897145078886, -214326336769241635972, 273734589844566426806, -328507421348487315620, 371631918426556417467, -398173517395211069400, 405059870372424103668, -392595939985522850520, 363298379468090785052, -321836198639929334360, 273428452818762340228, -223277900508932612440, 175523668676203203897, -133082108193349549500, 97460352039919380098, -69045412816208564540, 47381891843432749242, -31535995888765012620, 20380750630486151298, -12802110704918529900, 7823508563494000827, -4655029780790862480, 2698556854998430328, -1525245461735453840, 840744899146681352, -452330644977405200, 237462276441256984, -121774276517412304, 60939273524665675, -29806831982005612, 14221925699021450, -6635123365740524, 3017235423107194, -1341850087785820, 580846499411802, -245887031796540, 101098989237705, -40636744402968, 15815526668628, -6012638856984, 2203778686492, -787629443608, 269615816356, -89770500760, 28425416331, -8731916580, 2499444558, -682001316, 170471718, -41444628, 8617902, -1401396, 102849] v / evalPoly [0, 0, 0, 0, 0, 1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s1 s6).trans ?_
    exact rat_add_eq (G := [15]) (hD1 := s1_d) (hD2 := s6_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [0, 0, 0, 0, 0, 12313052858826720000, -49252211435306880000, 181659557237392080000, -480377171773033920000, 1106172228576436560000, -2219811901181804160000, 3965778778108399560000, -6488555447875485600000, 9700740595172718630000, -13514932904689755000000, 17549898858180309465000, -21424404937398096780000, 24705583322891811210000, -26960566195210147020000, 28026642955665135330000, -27741103005568807260000, 26291387035821689640000, -23864935737324309300000, 20809075947959114775000, -17471134505608554600000, 14125144669534658700000, -11045139698999457000000, 8336726862427878300000, -6105513428244851400000, 4328503842467590650000, -2982702551113310400000, 1996796896422370425000, -1299474220635130500000, 825264697980052350000, -508698502685597700000, 307657078632994590000, -180021869703471060000, 104016906330346260000, -57866218946939340000, 32026684183492095000, -16955178670246320000, 9007536882933720000, -4539593297286000000, 2318689822754160000, -1112168368789200000, 546813614906010000, -249410240619480000, 118133850764115000, -51160050174420000, 23353904917350000, -9580481059860000, 4214966353470000, -1632548549700000, 691950078720000, -251893370700000, 102762216045000, -34940405160000, 13700093580000, -4313436840000, 1621925100000, -467048520000, 167856390000, -43398000000, 14839515000, -3347100000, 1081170000, -202140000, 60930000, -8460000, 2340000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s13 : (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) + ((2 : ℝ) * logLb3 ((v - 2)))) + ((1 - rrOfV v) * ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5))))) = evalPoly [-315214153185964032000, 2048891995708766208000, -8722000810595939328000, 28192392251642691072000, -75285681069596126976000, 173282903451769729137120, -353405366123237653380480, 649320380185976025108048, -1091437584259054057497792, 1691397034510974237575568, -2441021076015367326095232, 3294953584456918622002248, -4188827320574752948978080, 5029792886093489266412070, -5732722566430413246361560, 6215518277893423631036945, -6433764745857668905674620, 6369568597310873901832718, -6047867051040756534527372, 5515915366341124228984078, -4842812117251563728132332, 4098621751314409142296988, -3349721460798051047342900, 2646929493232004050698795, -2025273495912747470003400, 1502137050379150680122820, -1081346246854721448053160, 756262354478939922174020, -514389185298346865585000, 340557435061194937546930, -219659718696567295284640, 138128278630467874889145, -84742015877024780237460, 50752014264689685434090, -29688846198121585985540, 16971427639631021318850, -9484554924340428597060, 5183639777950794342576, -2771450585880744969804, 1449865797112846440171, -742303582553008069104, 371976201404820166376, -182456974514570635760, 87604054011819018080, -41169601768125814160, 18936087075591030250, -8522362211704516600, 3752542588870833643, -1615806273340931812, 680230937894545538, -279774987152855252, 112387254338318578, -44045129081801140, 16834545425555820, -6264851775175500, 2269227049553625, -798105556421640, 272447525589636, -89966457817704, 28716252059476, -8820013028584, 2602014158206, -733101909520, 196390433355, -49645254540, 11709388230, -2548247580, 499844094, -86853276, 12545064, -1401396, 102849] v / evalPoly [0, 0, 0, 0, 0, 12313052858826720000, -49252211435306880000, 181659557237392080000, -480377171773033920000, 1106172228576436560000, -2219811901181804160000, 3965778778108399560000, -6488555447875485600000, 9700740595172718630000, -13514932904689755000000, 17549898858180309465000, -21424404937398096780000, 24705583322891811210000, -26960566195210147020000, 28026642955665135330000, -27741103005568807260000, 26291387035821689640000, -23864935737324309300000, 20809075947959114775000, -17471134505608554600000, 14125144669534658700000, -11045139698999457000000, 8336726862427878300000, -6105513428244851400000, 4328503842467590650000, -2982702551113310400000, 1996796896422370425000, -1299474220635130500000, 825264697980052350000, -508698502685597700000, 307657078632994590000, -180021869703471060000, 104016906330346260000, -57866218946939340000, 32026684183492095000, -16955178670246320000, 9007536882933720000, -4539593297286000000, 2318689822754160000, -1112168368789200000, 546813614906010000, -249410240619480000, 118133850764115000, -51160050174420000, 23353904917350000, -9580481059860000, 4214966353470000, -1632548549700000, 691950078720000, -251893370700000, 102762216045000, -34940405160000, 13700093580000, -4313436840000, 1621925100000, -467048520000, 167856390000, -43398000000, 14839515000, -3347100000, 1081170000, -202140000, 60930000, -8460000, 2340000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s12 s11).trans ?_
    exact rat_add_eq (G := [48750, 0, 7500, 0, 3750]) (hD1 := s12_d) (hD2 := s11_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s13

private def sur_3_35_N : List ℤ := [-32629119882383518372549, 150559688447034948202451, -613584850155405133152070, 1712755840111035290962930, -4312366416795275966920881, 8980712083066178013766119, -17228494364232699898573410, 29192910038555834751957590, -46151862087066427527407616, 66604594421925538504800384, -90454855826529799209275440, 114329672969220902808196560, -136877887911107023700599696, 154410394259090276684808304, -165876555751633234650547760, 169328121160539592544316240, -165350371234817090851960196, 154376867601212616694243804, -138418131309620382923568360, 119223519767580415625451640, -98959220179208480197829572, 79209469193579847605510428, -61283167352678890241617560, 45869774369808868241402440, -33274990898603871895766800, 23415711080489737044713200, -16007139419678792847813840, 10639057413043533724266160, -6882818703742791539552160, 4337328441265202453327840, -2664753251276720927422608, 1597109900208849152097392, -934450385852140078914070, 533983019941095711375930, -298182367784014579980452, 162766461132862635053548, -86886785412297884795470, 45366775039912547206530, -23175739684982240449772, 11584982386441368776228, -5667043571042247339936, 2713092855130134564064, -1270989408121951415632, 582711852682491880368, -261326759630504266704, 114665833489334549296, -49183437083553567952, 20630354658585104048, -8450581750695155124, 3382491448220056876, -1320098900772227816, 502919767391080184, -186414601874684884, 67349558860767116, -23607480815324888, 8046630404127112, -2651407525464784, 846415436359216, -260067485333168, 76946947930832, -21791492413568, 5886407602432, -1509134507888, 363090836112, -82017721965, 16987645035, -3234268998, 546478002, -80834025, 10500975, -952386, 82614]
private def sur_3_35_D : List ℤ := [127509611366184547500, 127509611366184547500, 557806781391131002500, 557806781391131002500, 717014716036470967500, 717014716036470967500, -452662365599695597500, -452662365599695597500, -2244670659633984120000, -2244670659633984120000, -2180123405597772360000, -2180123405597772360000, 341199847918424880000, 341199847918424880000, 2711868656137320240000, 2711868656137320240000, 2584811507291815230000, 2584811507291815230000, 615661946173267290000, 615661946173267290000, -1043550042965349930000, -1043550042965349930000, -1355694819868392750000, -1355694819868392750000, -792800450369481600000, -792800450369481600000, -172108836403797600000, -172108836403797600000, 140012891658606600000, 140012891658606600000, 190561423996377720000, 190561423996377720000, 134860625682508305000, 134860625682508305000, 71660502330331635000, 71660502330331635000, 31394526331650705000, 31394526331650705000, 11810247879323835000, 11810247879323835000, 3900083414557320000, 3900083414557320000, 1145356077552120000, 1145356077552120000, 301525445433600000, 301525445433600000, 71481188250720000, 71481188250720000, 15293776324950000, 15293776324950000, 2951140344930000, 2951140344930000, 512862272190000, 512862272190000, 79799834250000, 79799834250000, 11042731440000, 11042731440000, 1343430000000, 1343430000000, 140949000000, 140949000000, 12448440000, 12448440000, 884407500, 884407500, 46102500, 46102500, 1507500, 1507500, 22500, 22500]
private lemma sur_3_35_eq {v : ℝ} (hv : 3 ≤ v) :
    (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) + ((2 : ℝ) * ((6931 / 10000 : ℝ) + logLb3 (((v - 3) / 2))))) + ((1 - rrOfV v) * ((23025 / 10000 : ℝ) + logLb3 (((v ^ 2 - 9) / 10))))) = evalPoly sur_3_35_N v / evalPoly sur_3_35_D v := by
  have s1_d : evalPoly [1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 3) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s1 : (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) = evalPoly [-23790100069360687, 64546671461772748, -249811157229222106, 509350827984004684, -1136409729567329114, 1901917195679644028, -3162491013759341194, 4504096255165412380, -6153970938063706533, 7629624894423042600, -8991671401034152332, 9872640596337117480, -10316982245734798948, 10175111944837737640, -9593722623596635772, 8601620287488915560, -7406147203295120103, 6098830789270642500, -4839626143719155902, 3692299485756843460, -2720663909171194758, 1936855297933099380, -1333614280328304702, 890943451987478100, -576283890645163173, 362852545149233520, -221454674230081672, 131845233790050160, -76210224159526648, 43008557831138800, -23621178638983016, 12658912430915696, -6623346460546325, 3374118861034388, -1684751687130550, 815777408435476, -389042552484806, 178829257814180, -81470961060198, 35473135859460, -15436239806295, 6348320365032, -2638638531372, 1021729271016, -405411121508, 147030300392, -55593303644, 18708227240, -6685491669, 2045907420, -694979442, 191502684, -58992282, 13083372, -3934098, 782604, -173151] v / evalPoly [1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000] v := helper_g2_base4_sharp_eq (by linarith)
  have s2_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : ((v - 3) / 2) = evalPoly [-3, 1] v / evalPoly [2] v := by simp [evalPoly]; ring
  have s3_d : evalPoly [10] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : ((v ^ 2 - 9) / 10) = evalPoly [-9, 0, 1] v / evalPoly [10] v := by simp [evalPoly]; ring
  have s4_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s4 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s5_d : evalPoly [10000] v ≠ 0 := by simp [evalPoly]
  have s5 : (6931 / 10000 : ℝ) = evalPoly [6931] v / evalPoly [10000] v := by simp [evalPoly]
  have s6_d : evalPoly [15, 75, 150, 150, 75, 15] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : logLb3 (((v - 3) / 2)) = evalPoly [-1818, 1830, -1860, 460, -130, 46] v / evalPoly [15, 75, 150, 150, 75, 15] v := by
    refine (congrArg logLb3 s2).trans ?_
    exact rat_comp_eq (P := [0, 480, 960, 760, 280, 46]) (Q := [480, 1200, 1200, 600, 150, 15]) (deg := 5) (G := [1])
      (hF := fun z hz => logLb3_rat_eq z hz) (hV := s2_d) (hD := s6_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [30000, 150000, 300000, 300000, 150000, 30000] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : ((6931 / 10000 : ℝ) + logLb3 (((v - 3) / 2))) = evalPoly [-3615207, 3763965, -3512070, 1127930, -156035, 112793] v / evalPoly [30000, 150000, 300000, 300000, 150000, 30000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s5 s6).trans ?_
    exact rat_add_eq (G := [5]) (hD1 := s5_d) (hD2 := s6_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [15000, 75000, 150000, 150000, 75000, 15000] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : ((2 : ℝ) * ((6931 / 10000 : ℝ) + logLb3 (((v - 3) / 2)))) = evalPoly [-3615207, 3763965, -3512070, 1127930, -156035, 112793] v / evalPoly [15000, 75000, 150000, 150000, 75000, 15000] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : (1 - rrOfV v) = evalPoly [12, 0, 4] v / evalPoly [13, 0, 2, 0, 1] v := by
    unfold rrOfV; have hd : (v ^ 4 + 2 * v ^ 2 + 13 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [hd]; ring
  have s10_d : evalPoly [10000] v ≠ 0 := by simp [evalPoly]
  have s10 : (23025 / 10000 : ℝ) = evalPoly [23025] v / evalPoly [10000] v := by simp [evalPoly]
  have s11_d : evalPoly [2415765, 0, 1098075, 0, 199650, 0, 18150, 0, 825, 0, 15] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : logLb3 (((v ^ 2 - 9) / 10)) = evalPoly [-5189454, 0, -667770, 0, -66540, 0, 12460, 0, 730, 0, 46] v / evalPoly [2415765, 0, 1098075, 0, 199650, 0, 18150, 0, 825, 0, 15] v := by
    refine (congrArg logLb3 s3).trans ?_
    exact rat_comp_eq (P := [0, 480, 960, 760, 280, 46]) (Q := [480, 1200, 1200, 600, 150, 15]) (deg := 5) (G := [1])
      (hF := fun z hz => logLb3_rat_eq z hz) (hV := s3_d) (hD := s11_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [193261200, 0, 87846000, 0, 15972000, 0, 1452000, 0, 66000, 0, 1200] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : ((23025 / 10000 : ℝ) + logLb3 (((v ^ 2 - 9) / 10))) = evalPoly [29827593, 0, 148843815, 0, 31452330, 0, 4340030, 0, 210365, 0, 6443] v / evalPoly [193261200, 0, 87846000, 0, 15972000, 0, 1452000, 0, 66000, 0, 1200] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s10 s11).trans ?_
    exact rat_add_eq (G := [125]) (hD1 := s10_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [628098900, 0, 382130100, 0, 144147300, 0, 34666500, 0, 4933500, 0, 399900, 0, 17100, 0, 300] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : ((1 - rrOfV v) * ((23025 / 10000 : ℝ) + logLb3 (((v ^ 2 - 9) / 10)))) = evalPoly [89482779, 0, 476359038, 0, 243200805, 0, 44472420, 0, 4971125, 0, 229694, 0, 6443] v / evalPoly [628098900, 0, 382130100, 0, 144147300, 0, 34666500, 0, 4933500, 0, 399900, 0, 17100, 0, 300] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s9 s12).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s9_d) (hD2 := s12_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [395867182961250, 395867182961250, 1551830994945000, 1551830994945000, 1487954609583750, 1487954609583750, -2212906283280000, -2212906283280000, -6097718669253750, -6097718669253750, -3825562068135000, -3825562068135000, 3318234956088750, 3318234956088750, 7273718453880000, 7273718453880000, 4475191116476250, 4475191116476250, -747509458995000, -747509458995000, -3325643814611250, -3325643814611250, -2671592586120000, -2671592586120000, -968083982898750, -968083982898750, 151714264005000, 151714264005000, 466943303013750, 466943303013750, 375039307440000, 375039307440000, 208833766503750, 208833766503750, 93004231635000, 93004231635000, 34955882291250, 34955882291250, 11390859360000, 11390859360000, 3269244138750, 3269244138750, 832779675000, 832779675000, 189299846250, 189299846250, 38381400000, 38381400000, 6946458750, 6946458750, 1105695000, 1105695000, 157376250, 157376250, 18360000, 18360000, 2013750, 2013750, 135000, 135000, 11250, 11250] v ≠ 0 := (evalPoly_pos_on_Ici (a := 3) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s14 : ((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) + ((2 : ℝ) * ((6931 / 10000 : ℝ) + logLb3 (((v - 3) / 2))))) = evalPoly [-101356979078126287, 467372207109536213, -1859380868645606550, 5104478561338388450, -12536110561389006683, 25521275824852561817, -47636214379805830520, 78605374307386917480, -120578353648049070843, 168905793558945245657, -221981034399850508438, 271489163473094142562, -313720285813140540063, 341424785052997926437, -353116171786388543872, 346768324719421472128, -325210968451899803843, 291335635722972712657, -250298963773583428382, 206394337421120602618, -163818643686613706223, 125297782669017500277, -92542153747214495992, 66090483414604460008, -45705653624522576303, 30650906155613410197, -19952885731928025502, 12623444144771285498, -7768859054711439123, 4654000446254457377, -2717169461316049856, 1545578652706766144, -858300163146019773, 464500469422831727, -245825972916621858, 126738631180371142, -64000564382186113, 31453379668431387, -15164569472466408, 7103888405937592, -3269917688083297, 1458980641770203, -640696187389858, 271842869459142, -113717750884589, 45765099722911, -18190419188928, 6918849547072, -2603468865009, 930602424491, -329277761706, 109716611294, -36302985589, 11139733911, -3379614120, 931301880, -256230069, 61693431, -14468010, 2736990, -476193, 41307] v / evalPoly [395867182961250, 395867182961250, 1551830994945000, 1551830994945000, 1487954609583750, 1487954609583750, -2212906283280000, -2212906283280000, -6097718669253750, -6097718669253750, -3825562068135000, -3825562068135000, 3318234956088750, 3318234956088750, 7273718453880000, 7273718453880000, 4475191116476250, 4475191116476250, -747509458995000, -747509458995000, -3325643814611250, -3325643814611250, -2671592586120000, -2671592586120000, -968083982898750, -968083982898750, 151714264005000, 151714264005000, 466943303013750, 466943303013750, 375039307440000, 375039307440000, 208833766503750, 208833766503750, 93004231635000, 93004231635000, 34955882291250, 34955882291250, 11390859360000, 11390859360000, 3269244138750, 3269244138750, 832779675000, 832779675000, 189299846250, 189299846250, 38381400000, 38381400000, 6946458750, 6946458750, 1105695000, 1105695000, 157376250, 157376250, 18360000, 18360000, 2013750, 2013750, 135000, 135000, 11250, 11250] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s1 s8).trans ?_
    exact rat_add_eq (G := [60000]) (hD1 := s1_d) (hD2 := s8_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [127509611366184547500, 127509611366184547500, 557806781391131002500, 557806781391131002500, 717014716036470967500, 717014716036470967500, -452662365599695597500, -452662365599695597500, -2244670659633984120000, -2244670659633984120000, -2180123405597772360000, -2180123405597772360000, 341199847918424880000, 341199847918424880000, 2711868656137320240000, 2711868656137320240000, 2584811507291815230000, 2584811507291815230000, 615661946173267290000, 615661946173267290000, -1043550042965349930000, -1043550042965349930000, -1355694819868392750000, -1355694819868392750000, -792800450369481600000, -792800450369481600000, -172108836403797600000, -172108836403797600000, 140012891658606600000, 140012891658606600000, 190561423996377720000, 190561423996377720000, 134860625682508305000, 134860625682508305000, 71660502330331635000, 71660502330331635000, 31394526331650705000, 31394526331650705000, 11810247879323835000, 11810247879323835000, 3900083414557320000, 3900083414557320000, 1145356077552120000, 1145356077552120000, 301525445433600000, 301525445433600000, 71481188250720000, 71481188250720000, 15293776324950000, 15293776324950000, 2951140344930000, 2951140344930000, 512862272190000, 512862272190000, 79799834250000, 79799834250000, 11042731440000, 11042731440000, 1343430000000, 1343430000000, 140949000000, 140949000000, 12448440000, 12448440000, 884407500, 884407500, 46102500, 46102500, 1507500, 1507500, 22500, 22500] v ≠ 0 := (evalPoly_pos_on_Ici (a := 3) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s15 : (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) + ((2 : ℝ) * ((6931 / 10000 : ℝ) + logLb3 (((v - 3) / 2))))) + ((1 - rrOfV v) * ((23025 / 10000 : ℝ) + logLb3 (((v ^ 2 - 9) / 10))))) = evalPoly [-32629119882383518372549, 150559688447034948202451, -613584850155405133152070, 1712755840111035290962930, -4312366416795275966920881, 8980712083066178013766119, -17228494364232699898573410, 29192910038555834751957590, -46151862087066427527407616, 66604594421925538504800384, -90454855826529799209275440, 114329672969220902808196560, -136877887911107023700599696, 154410394259090276684808304, -165876555751633234650547760, 169328121160539592544316240, -165350371234817090851960196, 154376867601212616694243804, -138418131309620382923568360, 119223519767580415625451640, -98959220179208480197829572, 79209469193579847605510428, -61283167352678890241617560, 45869774369808868241402440, -33274990898603871895766800, 23415711080489737044713200, -16007139419678792847813840, 10639057413043533724266160, -6882818703742791539552160, 4337328441265202453327840, -2664753251276720927422608, 1597109900208849152097392, -934450385852140078914070, 533983019941095711375930, -298182367784014579980452, 162766461132862635053548, -86886785412297884795470, 45366775039912547206530, -23175739684982240449772, 11584982386441368776228, -5667043571042247339936, 2713092855130134564064, -1270989408121951415632, 582711852682491880368, -261326759630504266704, 114665833489334549296, -49183437083553567952, 20630354658585104048, -8450581750695155124, 3382491448220056876, -1320098900772227816, 502919767391080184, -186414601874684884, 67349558860767116, -23607480815324888, 8046630404127112, -2651407525464784, 846415436359216, -260067485333168, 76946947930832, -21791492413568, 5886407602432, -1509134507888, 363090836112, -82017721965, 16987645035, -3234268998, 546478002, -80834025, 10500975, -952386, 82614] v / evalPoly [127509611366184547500, 127509611366184547500, 557806781391131002500, 557806781391131002500, 717014716036470967500, 717014716036470967500, -452662365599695597500, -452662365599695597500, -2244670659633984120000, -2244670659633984120000, -2180123405597772360000, -2180123405597772360000, 341199847918424880000, 341199847918424880000, 2711868656137320240000, 2711868656137320240000, 2584811507291815230000, 2584811507291815230000, 615661946173267290000, 615661946173267290000, -1043550042965349930000, -1043550042965349930000, -1355694819868392750000, -1355694819868392750000, -792800450369481600000, -792800450369481600000, -172108836403797600000, -172108836403797600000, 140012891658606600000, 140012891658606600000, 190561423996377720000, 190561423996377720000, 134860625682508305000, 134860625682508305000, 71660502330331635000, 71660502330331635000, 31394526331650705000, 31394526331650705000, 11810247879323835000, 11810247879323835000, 3900083414557320000, 3900083414557320000, 1145356077552120000, 1145356077552120000, 301525445433600000, 301525445433600000, 71481188250720000, 71481188250720000, 15293776324950000, 15293776324950000, 2951140344930000, 2951140344930000, 512862272190000, 512862272190000, 79799834250000, 79799834250000, 11042731440000, 11042731440000, 1343430000000, 1343430000000, 140949000000, 140949000000, 12448440000, 12448440000, 884407500, 884407500, 46102500, 46102500, 1507500, 1507500, 22500, 22500] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s14 s13).trans ?_
    exact rat_add_eq (G := [1950, 0, 300, 0, 150]) (hD1 := s14_d) (hD2 := s13_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s15

private def sur_3_510_N : List ℤ := [-9432723456000, 61312702464000, -238055334912000, 694484264448000, -1643636945664000, 3318846197700960, -5866448709075840, 9165812527005264, -12876428497841856, 16407987265647216, -19143645740722944, 20580321203380872, -20505995634092832, 19014175649121966, -16477162654759416, 13379683602869073, -10209666004308828, 7336109182884120, -4971734468270388, 3182841853091466, -1926122238847188, 1102601171535774, -597171545835444, 305846530403167, -148075878013912, 67657317433776, -29131870934856, 11791956578868, -4471755123528, 1584298676074, -521101435744, 158559216927, -44219736012, 11211885576, -2559392196, 513003738, -89656068, 12750762, -1401396, 102849]
private def sur_3_510_D : List ℤ := [0, 0, 0, 0, 0, 368465760000, -1473863040000, 4539687120000, -10789433280000, 20881301040000, -35473489920000, 52394833800000, -69474166560000, 83381058990000, -90785081880000, 91208911545000, -84175224300000, 72148114260000, -57591675540000, 42754319910000, -29884459140000, 19467541890000, -11989016820000, 6927325515000, -3760909560000, 1942417800000, -924499080000, 428687820000, -176518440000, 73618290000, -25614720000, 9613215000, -2719260000, 918900000, -198180000, 60390000, -8820000, 2430000, -180000, 45000]
private lemma sur_3_510_eq {v : ℝ} (hv : 5 ≤ v) :
    (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) + ((2 : ℝ) * logLb3 ((v - 2)))) + ((1 - rrOfV v) * ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5))))) = evalPoly sur_3_510_N v / evalPoly sur_3_510_D v := by
  have s1_d : evalPoly [47385000, -189540000, 544320000, -1229580000, 2218590000, -3484620000, 4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000, 3015540000, -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000, 11790000, -3420000, 1080000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 5) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s1 : (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) = evalPoly [1692921429, -7687795716, 10909805544, -7973683596, -1661590530, 14807257236, -27408563952, 35656818108, -38128967465, 34893949784, -28488696144, 21117327624, -14436874860, 9158968488, -5403500672, 3001283576, -1544436141, 742387308, -320740056, 126887364, -46774962, 14648580, -4280400, 782604, -173151] v / evalPoly [47385000, -189540000, 544320000, -1229580000, 2218590000, -3484620000, 4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000, 3015540000, -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000, 11790000, -3420000, 1080000, -180000, 45000] v := helper_g2_base4_poly_eq (by linarith)
  have s2_d : evalPoly [1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (v - 2) = evalPoly [-2, 1] v / evalPoly [1] v := by simp [evalPoly]; ring
  have s3_d : evalPoly [5] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : ((v ^ 2 - 4) / 5) = evalPoly [-4, 0, 1] v / evalPoly [5] v := by simp [evalPoly]; ring
  have s4_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s4 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s5_d : evalPoly [0, 0, 0, 0, 0, 15] v ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : logLb3 ((v - 2)) = evalPoly [-192, 480, -560, 360, -180, 46] v / evalPoly [0, 0, 0, 0, 0, 15] v := by
    refine (congrArg logLb3 s2).trans ?_
    exact rat_comp_eq (P := [0, 480, 960, 760, 280, 46]) (Q := [480, 1200, 1200, 600, 150, 15]) (deg := 5) (G := [1])
      (hF := fun z hz => logLb3_rat_eq z hz) (hV := s2_d) (hD := s5_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 0, 0, 0, 15] v ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((2 : ℝ) * logLb3 ((v - 2))) = evalPoly [-384, 960, -1120, 720, -360, 92] v / evalPoly [0, 0, 0, 0, 0, 15] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s5).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (1 - rrOfV v) = evalPoly [12, 0, 4] v / evalPoly [13, 0, 2, 0, 1] v := by
    unfold rrOfV; have hd : (v ^ 4 + 2 * v ^ 2 + 13 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [hd]; ring
  have s8_d : evalPoly [10000] v ≠ 0 := by simp [evalPoly]
  have s8 : (16094 / 10000 : ℝ) = evalPoly [16094] v / evalPoly [10000] v := by simp [evalPoly]
  have s9_d : evalPoly [116640, 0, 97200, 0, 32400, 0, 5400, 0, 450, 0, 15] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : logLb3 (((v ^ 2 - 4) / 5)) = evalPoly [-184704, 0, -47520, 0, -3040, 0, 3960, 0, 480, 0, 46] v / evalPoly [116640, 0, 97200, 0, 32400, 0, 5400, 0, 450, 0, 15] v := by
    refine (congrArg logLb3 s3).trans ?_
    exact rat_comp_eq (P := [0, 480, 960, 760, 280, 46]) (Q := [480, 1200, 1200, 600, 150, 15]) (deg := 5) (G := [1])
      (hF := fun z hz => logLb3_rat_eq z hz) (hV := s3_d) (hD := s9_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [116640000, 0, 97200000, 0, 32400000, 0, 5400000, 0, 450000, 0, 15000] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5))) = evalPoly [3016416, 0, 108913680, 0, 49104560, 0, 12650760, 0, 1204230, 0, 70141] v / evalPoly [116640000, 0, 97200000, 0, 32400000, 0, 5400000, 0, 450000, 0, 15000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s8 s9).trans ?_
    exact rat_add_eq (G := [10]) (hD1 := s8_d) (hD2 := s9_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [379080000, 0, 374220000, 0, 183060000, 0, 58050000, 0, 12262500, 0, 1623750, 0, 120000, 0, 3750] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : ((1 - rrOfV v) * ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5)))) = evalPoly [9049248, 0, 329757456, 0, 256227360, 0, 87056840, 0, 16263450, 0, 1414653, 0, 70141] v / evalPoly [379080000, 0, 374220000, 0, 183060000, 0, 58050000, 0, 12262500, 0, 1623750, 0, 120000, 0, 3750] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s10).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s7_d) (hD2 := s10_d) (hD := s11_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [0, 0, 0, 0, 0, 47385000, -189540000, 544320000, -1229580000, 2218590000, -3484620000, 4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000, 3015540000, -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000, 11790000, -3420000, 1080000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 5) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s12 : ((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) + ((2 : ℝ) * logLb3 ((v - 2)))) = evalPoly [-1213056000, 7884864000, -29603232000, 82740528000, -186366744000, 355664541429, -590840707716, 858941357544, -1110214771596, 1291089409470, -1362593974764, 1313024412048, -1161289253892, 945775620535, -711992866216, 496460423856, -321061424376, 192872773140, -107620999512, 55776483328, -26788356424, 11877767859, -4841308692, 1798747944, -602328636, 175777038, -44247420, 8823600, -1401396, 102849] v / evalPoly [0, 0, 0, 0, 0, 47385000, -189540000, 544320000, -1229580000, 2218590000, -3484620000, 4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000, 3015540000, -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000, 11790000, -3420000, 1080000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s1 s6).trans ?_
    exact rat_add_eq (G := [15]) (hD1 := s1_d) (hD2 := s6_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [0, 0, 0, 0, 0, 368465760000, -1473863040000, 4539687120000, -10789433280000, 20881301040000, -35473489920000, 52394833800000, -69474166560000, 83381058990000, -90785081880000, 91208911545000, -84175224300000, 72148114260000, -57591675540000, 42754319910000, -29884459140000, 19467541890000, -11989016820000, 6927325515000, -3760909560000, 1942417800000, -924499080000, 428687820000, -176518440000, 73618290000, -25614720000, 9613215000, -2719260000, 918900000, -198180000, 60390000, -8820000, 2430000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 5) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s13 : (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) + ((2 : ℝ) * logLb3 ((v - 2)))) + ((1 - rrOfV v) * ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5))))) = evalPoly [-9432723456000, 61312702464000, -238055334912000, 694484264448000, -1643636945664000, 3318846197700960, -5866448709075840, 9165812527005264, -12876428497841856, 16407987265647216, -19143645740722944, 20580321203380872, -20505995634092832, 19014175649121966, -16477162654759416, 13379683602869073, -10209666004308828, 7336109182884120, -4971734468270388, 3182841853091466, -1926122238847188, 1102601171535774, -597171545835444, 305846530403167, -148075878013912, 67657317433776, -29131870934856, 11791956578868, -4471755123528, 1584298676074, -521101435744, 158559216927, -44219736012, 11211885576, -2559392196, 513003738, -89656068, 12750762, -1401396, 102849] v / evalPoly [0, 0, 0, 0, 0, 368465760000, -1473863040000, 4539687120000, -10789433280000, 20881301040000, -35473489920000, 52394833800000, -69474166560000, 83381058990000, -90785081880000, 91208911545000, -84175224300000, 72148114260000, -57591675540000, 42754319910000, -29884459140000, 19467541890000, -11989016820000, 6927325515000, -3760909560000, 1942417800000, -924499080000, 428687820000, -176518440000, 73618290000, -25614720000, 9613215000, -2719260000, 918900000, -198180000, 60390000, -8820000, 2430000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s12 s11).trans ?_
    exact rat_add_eq (G := [48750, 0, 7500, 0, 3750]) (hD1 := s12_d) (hD2 := s11_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s13

private def sur_3_10oo_N : List ℤ := [241955681, -557621362, 449378003, -650824644, 323751547, -511568450, 315615361, -533692272, 470685098, -540617924, 455467102, -331856280, 255126486, -120816692, 87138082, -25199472, 18334341, -3059210, 2397823, -106436, 145951, 4534, 2733]
private def sur_3_10oo_D : List ℤ := [5265000, -10530000, 34155000, -57780000, 96795000, -135810000, 157785000, -179760000, 164330000, -148900000, 115310000, -81720000, 56310000, -30900000, 19570000, -8240000, 4885000, -1530000, 855000, -180000, 95000, -10000, 5000]
private lemma sur_3_10oo_eq {v : ℝ} (hv : 10 ≤ v) :
    (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small2Fn ((s0OfV v)) - ((yOfV v) * expEven2Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) + (43944 / 10000 : ℝ)) + ((1 - rrOfV v) * (43944 / 10000 : ℝ))) = evalPoly sur_3_10oo_N v / evalPoly sur_3_10oo_D v := by
  have s1_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (rrOfV v) = evalPoly [1, 0, -2, 0, 1] v / evalPoly [13, 0, 2, 0, 1] v := by unfold rrOfV; simp [evalPoly]; ring
  have s3_d : evalPoly [26, 0, 4, 0, 2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : ((2 * yOfV v) * (rrOfV v)) = evalPoly [-1, 0, 3, 0, -3, 0, 1] v / evalPoly [26, 0, 4, 0, 2] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s2).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s2_d) (hD := s3_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s4 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s5_d : evalPoly [10000, -20000, 30000, -40000, 30000, -20000, 10000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s5 : e1Small2Fn ((s0OfV v)) = evalPoly [-85773, 51546, -57319, 63092, -17319, 11546, -5773] v / evalPoly [10000, -20000, 30000, -40000, 30000, -20000, 10000] v := by
    refine (congrArg e1Small2Fn s4).trans ?_
    exact rat_comp_eq (P := [-5773, 10000, -2500]) (Q := [10000]) (deg := 2) (G := [1])
      (hF := fun z hz => e1Small2_rat_eq z hz) (hV := s4_d) (hD := s5_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by unfold yOfV; simp [evalPoly]; ring
  have s7_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s7 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1, 1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s8_d : evalPoly [1, -2, 3, -4, 3, -2, 1] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s8 : expEven2Fn ((s0OfV v)) = evalPoly [13, -6, 7, -8, 3, -2, 1] v / evalPoly [1, -2, 3, -4, 3, -2, 1] v := by
    refine (congrArg expEven2Fn s7).trans ?_
    exact rat_comp_eq (P := [2, -2, 1]) (Q := [2]) (deg := 2) (G := [2])
      (hF := fun z hz => expEven2_rat_eq z hz) (hV := s7_d) (hD := s8_d) (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [-4, 4, -8, 8, -4, 4] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s9 : ((yOfV v) * expEven2Fn ((s0OfV v))) = evalPoly [13, 7, 1, -1, -5, 1, -1, 1] v / evalPoly [-4, 4, -8, 8, -4, 4] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s6 s8).trans ?_
    exact rat_mul_eq (G := [-1, 1]) (hD1 := s6_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s10 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s11_d : evalPoly [10000, -20000, 20000, -20000, 10000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s11 : (e1Small2Fn ((s0OfV v)) - ((yOfV v) * expEven2Fn ((s0OfV v)))) = evalPoly [-53273, 36546, -19046, 21546, -8273, 5000, -2500] v / evalPoly [10000, -20000, 20000, -20000, 10000] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s5 s9).trans ?_
    exact rat_sub_eq (G := [-4, 4, -12, 12, -12, 12, -4, 4]) (hD1 := s5_d) (hD2 := s9_d) (hD := s11_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [5000, -10000, 10000, -10000, 5000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s12 : ((2 : ℝ) * (e1Small2Fn ((s0OfV v)) - ((yOfV v) * expEven2Fn ((s0OfV v))))) = evalPoly [-53273, 36546, -19046, 21546, -8273, 5000, -2500] v / evalPoly [5000, -10000, 10000, -10000, 5000] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s10 s11).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s10_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : (2 - rrOfV v) = evalPoly [25, 0, 6, 0, 1] v / evalPoly [13, 0, 2, 0, 1] v := by
    unfold rrOfV; have hd : (v ^ 4 + 2 * v ^ 2 + 13 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [hd]; ring
  have s14_d : evalPoly [10000] v ≠ 0 := by simp [evalPoly]
  have s14 : (6932 / 10000 : ℝ) = evalPoly [6932] v / evalPoly [10000] v := by simp [evalPoly]
  have s15_d : evalPoly [32500, 0, 5000, 0, 2500] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s15 : ((2 - rrOfV v) * (6932 / 10000 : ℝ)) = evalPoly [43325, 0, 10398, 0, 1733] v / evalPoly [32500, 0, 5000, 0, 2500] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s13 s14).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s13_d) (hD2 := s14_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s16_d : evalPoly [9, 0, 24, 0, 22, 0, 8, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : (d2OfV v) = evalPoly [-136, 0, -68, 0, 0, 0, 12] v / evalPoly [9, 0, 24, 0, 22, 0, 8, 0, 1] v := by
    rw [eq_div_iff s16_d]; unfold d2OfV rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h1 : (v ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h1, h3]; ring
  have s17_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s17 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s18_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s18 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s19_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : ((d2OfV v) * (d2OfV v)) = evalPoly [18496, 0, 18496, 0, 4624, 0, -3264, 0, -1632, 0, 0, 0, 144] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s16 s16).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s16_d) (hD2 := s16_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s20_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s20 : ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v))) = evalPoly [9248, 0, 9248, 0, 2312, 0, -1632, 0, -816, 0, 0, 0, 72] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s18 s19).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s18_d) (hD2 := s19_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s21_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s21 : ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))) = evalPoly [8024, 0, 5372, 0, -2312, 0, -4108, 0, -1208, 0, 196, 0, 168, 0, 12] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s16 s20).trans ?_
    exact rat_add_eq (G := [9, 0, 24, 0, 22, 0, 8, 0, 1]) (hD1 := s16_d) (hD2 := s20_d) (hD := s21_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s22_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s22 : ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v))))) = evalPoly [4012, 0, 2686, 0, -1156, 0, -2054, 0, -604, 0, 98, 0, 84, 0, 6] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s17 s21).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s17_d) (hD2 := s21_d) (hD := s22_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s23_d : evalPoly [65000, -130000, 140000, -150000, 90000, -30000, 20000, -10000, 5000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s23 : (((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small2Fn ((s0OfV v)) - ((yOfV v) * expEven2Fn ((s0OfV v)))))) = evalPoly [-695049, 480098, -351644, 343190, -193914, 144638, -73092, 41546, -15773] v / evalPoly [65000, -130000, 140000, -150000, 90000, -30000, 20000, -10000, 5000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s3 s12).trans ?_
    exact rat_add_eq (G := [2]) (hD1 := s3_d) (hD2 := s12_d) (hD := s23_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s24_d : evalPoly [65000, -130000, 140000, -150000, 90000, -30000, 20000, -10000, 5000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s24 : ((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small2Fn ((s0OfV v)) - ((yOfV v) * expEven2Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) = evalPoly [-781699, 653398, -545740, 558082, -325622, 193162, -100820, 48478, -19239] v / evalPoly [65000, -130000, 140000, -150000, 90000, -30000, 20000, -10000, 5000] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s23 s15).trans ?_
    exact rat_sub_eq (G := [32500, 0, 5000, 0, 2500]) (hD1 := s23_d) (hD2 := s15_d) (hD := s24_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s25_d : evalPoly [5265000, -10530000, 34155000, -57780000, 96795000, -135810000, 157785000, -179760000, 164330000, -148900000, 115310000, -81720000, 56310000, -30900000, 19570000, -8240000, 4885000, -1530000, 855000, -180000, 95000, -10000, 5000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s25 : (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small2Fn ((s0OfV v)) - ((yOfV v) * expEven2Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) = evalPoly [197462381, -468634762, 156908711, -154872660, -516875201, 673733062, -1073828003, 1059892944, -992342494, 791852044, -573657434, 393922824, -239287458, 142232092, -76201766, 38431440, -18512703, 7003966, -3117149, 860332, -359405, 48478, -19239] v / evalPoly [5265000, -10530000, 34155000, -57780000, 96795000, -135810000, 157785000, -179760000, 164330000, -148900000, 115310000, -81720000, 56310000, -30900000, 19570000, -8240000, 4885000, -1530000, 855000, -180000, 95000, -10000, 5000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s24 s22).trans ?_
    exact rat_add_eq (G := [1, 0, 1]) (hD1 := s24_d) (hD2 := s22_d) (hD := s25_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s26_d : evalPoly [10000] v ≠ 0 := by simp [evalPoly]
  have s26 : (43944 / 10000 : ℝ) = evalPoly [43944] v / evalPoly [10000] v := by simp [evalPoly]
  have s27_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s27 : (1 - rrOfV v) = evalPoly [12, 0, 4] v / evalPoly [13, 0, 2, 0, 1] v := by
    unfold rrOfV; have hd : (v ^ 4 + 2 * v ^ 2 + 13 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [hd]; ring
  have s28_d : evalPoly [10000] v ≠ 0 := by simp [evalPoly]
  have s28 : (43944 / 10000 : ℝ) = evalPoly [43944] v / evalPoly [10000] v := by simp [evalPoly]
  have s29_d : evalPoly [8125, 0, 1250, 0, 625] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s29 : ((1 - rrOfV v) * (43944 / 10000 : ℝ)) = evalPoly [32958, 0, 10986] v / evalPoly [8125, 0, 1250, 0, 625] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s27 s28).trans ?_
    exact rat_mul_eq (G := [16]) (hD1 := s27_d) (hD2 := s28_d) (hD := s29_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s30_d : evalPoly [5265000, -10530000, 34155000, -57780000, 96795000, -135810000, 157785000, -179760000, 164330000, -148900000, 115310000, -81720000, 56310000, -30900000, 19570000, -8240000, 4885000, -1530000, 855000, -180000, 95000, -10000, 5000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s30 : ((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small2Fn ((s0OfV v)) - ((yOfV v) * expEven2Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) + (43944 / 10000 : ℝ)) = evalPoly [220598897, -514907794, 306999443, -408781092, -91519253, 76929598, -380457599, 269955600, -270210742, 137525884, -66939170, 34812456, 8161206, 6445132, 9796642, 2221584, 2953941, 280534, 640063, 69340, 58063, 4534, 2733] v / evalPoly [5265000, -10530000, 34155000, -57780000, 96795000, -135810000, 157785000, -179760000, 164330000, -148900000, 115310000, -81720000, 56310000, -30900000, 19570000, -8240000, 4885000, -1530000, 855000, -180000, 95000, -10000, 5000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s25 s26).trans ?_
    exact rat_add_eq (G := [10000]) (hD1 := s25_d) (hD2 := s26_d) (hD := s30_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s31_d : evalPoly [5265000, -10530000, 34155000, -57780000, 96795000, -135810000, 157785000, -179760000, 164330000, -148900000, 115310000, -81720000, 56310000, -30900000, 19570000, -8240000, 4885000, -1530000, 855000, -180000, 95000, -10000, 5000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s31 : (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small2Fn ((s0OfV v)) - ((yOfV v) * expEven2Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) + (43944 / 10000 : ℝ)) + ((1 - rrOfV v) * (43944 / 10000 : ℝ))) = evalPoly [241955681, -557621362, 449378003, -650824644, 323751547, -511568450, 315615361, -533692272, 470685098, -540617924, 455467102, -331856280, 255126486, -120816692, 87138082, -25199472, 18334341, -3059210, 2397823, -106436, 145951, 4534, 2733] v / evalPoly [5265000, -10530000, 34155000, -57780000, 96795000, -135810000, 157785000, -179760000, 164330000, -148900000, 115310000, -81720000, 56310000, -30900000, 19570000, -8240000, 4885000, -1530000, 855000, -180000, 95000, -10000, 5000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s30 s29).trans ?_
    exact rat_add_eq (G := [8125, 0, 1250, 0, 625]) (hD1 := s30_d) (hD2 := s29_d) (hD := s31_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s31

theorem cert_01_1a_0_2 {y : ℝ} (hlo : (0 : ℝ) < y) (hhi : y ≤ (2 : ℝ)) :
    0 < ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y))))) := by
  rw [sur_1a_02_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ioc (p := sur_1a_02_N) (a := 0) (b := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Ioc (p := sur_1a_02_D) (a := 0) (b := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_02_1a_2_4 {y : ℝ} (hlo : (2 : ℝ) ≤ y) (hhi : y ≤ (4 : ℝ)) :
    0 < ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) := by
  rw [sur_1a_24_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_1a_24_N) (a := 2) (b := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_1a_24_D) (a := 2) (b := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_03_1a_4_oo {y : ℝ} (hlo : (4 : ℝ) ≤ y) :
    0 < ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - (13862 / 10000 : ℝ))) := by
  rw [sur_1a_4oo_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ici (p := sur_1a_4oo_N) (a := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ici (p := sur_1a_4oo_D) (a := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_04_lemma_y2_gt_1_add_r2 {y : ℝ} (hlo : (2 : ℝ) ≤ y) :
    0 < (y ^ 2 - (1 + rOfY y ^ 2)) := by
  rw [sur_lem_y2_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ici (p := sur_lem_y2_N) (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ici (p := sur_lem_y2_D) (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_05_1b_0_half {y : ℝ} (hlo : (0 : ℝ) < y) (hhi : y ≤ (1 / 2 : ℝ)) :
    0 < ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) := by
  rw [sur_1b_lo_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ioc (p := sur_1b_lo_N) (a := 0) (b := 1) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Ioc (p := sur_1b_lo_D) (a := 0) (b := 1) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_06_1b_half_1 {y : ℝ} (hlo : (1 / 2 : ℝ) ≤ y) (hhi : y ≤ (1 : ℝ)) :
    0 < ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) := by
  rw [sur_1b_mid_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_1b_mid_N) (a := 1) (b := 2) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_1b_mid_D) (a := 1) (b := 2) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_07_1b_1_2 {y : ℝ} (hlo : (1 : ℝ) ≤ y) (hhi : y ≤ (2 : ℝ)) :
    0 < ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) := by
  rw [sur_1b_mid_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_1b_mid_N) (a := 1) (b := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_1b_mid_D) (a := 1) (b := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_08_1b_2_4 {y : ℝ} (hlo : (2 : ℝ) ≤ y) (hhi : y ≤ (4 : ℝ)) :
    0 < ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) := by
  rw [sur_1b_hi_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_1b_hi_N) (a := 2) (b := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_1b_hi_D) (a := 2) (b := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_09_1b_4_8 {y : ℝ} (hlo : (4 : ℝ) ≤ y) (hhi : y ≤ (8 : ℝ)) :
    0 < ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) := by
  rw [sur_1b_hi_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_1b_hi_N) (a := 4) (b := 8) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_1b_hi_D) (a := 4) (b := 8) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_10_1b_8_oo {y : ℝ} (hlo : (8 : ℝ) ≤ y) :
    0 < ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y + 1)) * (20794 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) := by
  rw [sur_1b_8oo_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ici (p := sur_1b_8oo_N) (a := 8) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ici (p := sur_1b_8oo_D) (a := 8) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_11_lemma_Delta3_pos {y : ℝ} (hlo : (0 : ℝ) < y) :
    0 < (Delta3 y) := by
  rw [sur_lem_Delta3_pos_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ioi (p := sur_lem_Delta3_pos_N) (a := 0) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ioi (p := sur_lem_Delta3_pos_D) (a := 0) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_12_lemma_Delta3_lt_one {y : ℝ} (hlo : (0 : ℝ) ≤ y) :
    0 < ((1 : ℝ) - (Delta3 y)) := by
  rw [sur_lem_Delta3_lt1_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ici (p := sur_lem_Delta3_lt1_N) (a := 0) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ici (p := sur_lem_Delta3_lt1_D) (a := 0) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_13_2_0_half {y : ℝ} (hlo : (0 : ℝ) < y) (hhi : y ≤ (1 / 2 : ℝ)) :
    0 < ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) := by
  rw [sur_2_lo_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ioc (p := sur_2_lo_N) (a := 0) (b := 1) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Ioc (p := sur_2_lo_D) (a := 0) (b := 1) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_14_lemma_exp_half_lb {u : ℝ} (hlo : (0 : ℝ) ≤ u) (hhi : u ≤ (1 : ℝ)) :
    0 < (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := by
  rw [sur_lem_ehalf_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_lem_ehalf_N) (a := 0) (b := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_lem_ehalf_D) (a := 0) (b := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_15_2_half_1 {y : ℝ} (hlo : (1 / 2 : ℝ) ≤ y) (hhi : y ≤ (1 : ℝ)) :
    0 < (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) + ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) := by
  rw [sur_2_mid_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_2_mid_N) (a := 1) (b := 2) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_2_mid_D) (a := 1) (b := 2) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_16_2_1_2 {y : ℝ} (hlo : (1 : ℝ) ≤ y) (hhi : y ≤ (2 : ℝ)) :
    0 < (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) + ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) := by
  rw [sur_2_mid_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_2_mid_N) (a := 1) (b := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_2_mid_D) (a := 1) (b := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_17_lemma_exp_inv_y_lb {y : ℝ} (hlo : (2 : ℝ) ≤ y) :
    0 < expOdd3Fn ((1 / y)) := by
  rw [sur_lem_eodd_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ici (p := sur_lem_eodd_N) (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ici (p := sur_lem_eodd_D) (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_18_2_2_4 {y : ℝ} (hlo : (2 : ℝ) ≤ y) (hhi : y ≤ (4 : ℝ)) :
    0 < ((((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) := by
  rw [sur_2_hi_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_2_hi_N) (a := 2) (b := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_2_hi_D) (a := 2) (b := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_19_2_4_8 {y : ℝ} (hlo : (4 : ℝ) ≤ y) (hhi : y ≤ (8 : ℝ)) :
    0 < ((((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) := by
  rw [sur_2_hi_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_2_hi_N) (a := 4) (b := 8) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_2_hi_D) (a := 4) (b := 8) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_20_2_8_16 {y : ℝ} (hlo : (8 : ℝ) ≤ y) (hhi : y ≤ (16 : ℝ)) :
    0 < ((((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) := by
  rw [sur_2_hi_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_2_hi_N) (a := 8) (b := 16) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_2_hi_D) (a := 8) (b := 16) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_21_2_16_oo {y : ℝ} (hlo : (16 : ℝ) ≤ y) :
    0 < (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((1 - 1 / y) * (Delta3 y))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) := by
  rw [sur_2_far_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ici (p := sur_2_far_N) (a := 16) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ici (p := sur_2_far_D) (a := 16) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_22_lemma_y_gt_R4 {v : ℝ} (hlo : (1 : ℝ) < v) :
    0 < ((yOfV v) - padeR4 ((s0OfV v))) := by
  rw [sur_lem_yR4_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ioi (p := sur_lem_yR4_N) (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ioi (p := sur_lem_yR4_D) (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_23_lemma_y_gt_R5 {v : ℝ} (hlo : (1 : ℝ) < v) :
    0 < ((yOfV v) - padeR5 ((s0OfV v))) := by
  rw [sur_lem_yR5_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ioi (p := sur_lem_yR5_N) (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ioi (p := sur_lem_yR5_D) (a := 1) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_24_3_1_3half {v : ℝ} (hlo : (1 : ℝ) < v) (hhi : v ≤ (3 / 2 : ℝ)) :
    0 < (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v)))))) - ((1 / 2 : ℝ) * (rOfY (yOfV v) ^ 2))) := by
  rw [sur_3_lo_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ioc (p := sur_3_lo_N) (a := 2) (b := 3) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Ioc (p := sur_3_lo_D) (a := 2) (b := 3) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_25_3_3half_2 {v : ℝ} (hlo : (3 / 2 : ℝ) ≤ v) (hhi : v ≤ (2 : ℝ)) :
    0 < (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v)))))) - ((1 / 2 : ℝ) * logUb2 ((rOfY (yOfV v) ^ 2)))) := by
  rw [sur_3_mid_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_3_mid_N) (a := 3) (b := 4) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_3_mid_D) (a := 3) (b := 4) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_26_lemma_d2_pos {v : ℝ} (hlo : (2 : ℝ) ≤ v) :
    0 < (d2OfV v) := by
  rw [sur_lem_d2_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ici (p := sur_lem_d2_N) (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ici (p := sur_lem_d2_D) (a := 2) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

theorem cert_27_3_2_3 {v : ℝ} (hlo : (2 : ℝ) ≤ v) (hhi : v ≤ (3 : ℝ)) :
    0 < (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) + ((2 : ℝ) * logLb3 ((v - 2)))) + ((1 - rrOfV v) * ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5))))) := by
  rw [sur_3_23_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_3_23_N) (a := 2) (b := 3) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_3_23_D) (a := 2) (b := 3) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_28_3_3_4 {v : ℝ} (hlo : (3 : ℝ) ≤ v) (hhi : v ≤ (4 : ℝ)) :
    0 < (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) + ((2 : ℝ) * ((6931 / 10000 : ℝ) + logLb3 (((v - 3) / 2))))) + ((1 - rrOfV v) * ((23025 / 10000 : ℝ) + logLb3 (((v ^ 2 - 9) / 10))))) := by
  rw [sur_3_35_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_3_35_N) (a := 3) (b := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_3_35_D) (a := 3) (b := 4) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_29_3_4_5 {v : ℝ} (hlo : (4 : ℝ) ≤ v) (hhi : v ≤ (5 : ℝ)) :
    0 < (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v))))) + ((2 : ℝ) * ((6931 / 10000 : ℝ) + logLb3 (((v - 3) / 2))))) + ((1 - rrOfV v) * ((23025 / 10000 : ℝ) + logLb3 (((v ^ 2 - 9) / 10))))) := by
  rw [sur_3_35_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_3_35_N) (a := 4) (b := 5) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_3_35_D) (a := 4) (b := 5) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_30_3_5_10 {v : ℝ} (hlo : (5 : ℝ) ≤ v) (hhi : v ≤ (10 : ℝ)) :
    0 < (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) + ((2 : ℝ) * logLb3 ((v - 2)))) + ((1 - rrOfV v) * ((16094 / 10000 : ℝ) + logLb3 (((v ^ 2 - 4) / 5))))) := by
  rw [sur_3_510_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Icc (p := sur_3_510_N) (a := 5) (b := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)) (evalPoly_pos_on_Icc (p := sur_3_510_D) (a := 5) (b := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))

theorem cert_31_3_10_oo {v : ℝ} (hlo : (10 : ℝ) ≤ v) :
    0 < (((((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small2Fn ((s0OfV v)) - ((yOfV v) * expEven2Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) + (43944 / 10000 : ℝ)) + ((1 - rrOfV v) * (43944 / 10000 : ℝ))) := by
  rw [sur_3_10oo_eq (by linarith)]
  exact div_pos (evalPoly_pos_on_Ici (p := sur_3_10oo_N) (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)) (evalPoly_pos_on_Ici (p := sur_3_10oo_D) (a := 10) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith))

/-! ### Section 4: Exact Analytic Bridges & Master Scalar Gap Theorems (`k ≥ 4`, `k = 3`, `k = 2`, All `k ≥ 2`) -/

/-- Exact factor `r(y) / (1 + r(y)) = y^2 / (y^2 + y + 1)`. -/
lemma rOfY_div_one_add {y : ℝ} (hy : 0 < y) :
    rOfY y / (1 + rOfY y) = y ^ 2 / (y ^ 2 + y + 1) := by
  unfold rOfY
  have h1 : (1 + y : ℝ) ≠ 0 := by linarith
  have h2 : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
  field_simp [h1, h2]; ring

lemma one_div_one_add_rOfY {y : ℝ} (hy : 0 < y) :
    1 / (1 + rOfY y) = (1 + y) / (y ^ 2 + y + 1) := by
  unfold rOfY
  have h1 : (1 + y : ℝ) ≠ 0 := by linarith
  have h2 : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
  field_simp [h1, h2]; ring

lemma t0Smooth_div {k : ℕ} {y : ℝ} (hy : 0 < y) :
    t0Smooth k y / (1 + (k : ℝ) * y) = 1 / y := by
  unfold t0Smooth
  have h1 : (1 + (k : ℝ) * y : ℝ) ≠ 0 := by positivity
  field_simp [hy.ne', h1]

/-- Combinatorial falling-factorial bound `k! / ((k - j)! * k^j) ≤ 1` for `j ≤ k`. -/
lemma descFactorial_div_pow_le_one {k j : ℕ} (hk : 1 ≤ k) (hjk : j ≤ k) :
    (k.factorial : ℝ) / (((k - j).factorial : ℝ) * (k : ℝ) ^ j) ≤ 1 := by
  have hnat : k.factorial ≤ (k - j).factorial * k ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : k - j = (k - (j + 1)) + 1 := by omega
      have hfac : (k - j).factorial = (k - j) * (k - (j + 1)).factorial := by
        conv_lhs => rw [h1]
        rw [Nat.factorial_succ, ← h1]
      have hle_k : k - j ≤ k := Nat.sub_le k j
      calc k.factorial
          ≤ (k - j).factorial * k ^ j := ih (by omega)
        _ = (k - j) * (k - (j + 1)).factorial * k ^ j := by rw [hfac]
        _ ≤ k * (k - (j + 1)).factorial * k ^ j :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle_k)
        _ = (k - (j + 1)).factorial * k ^ (j + 1) := by rw [pow_succ']; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((k - j).factorial : ℝ) * (k : ℝ) ^ j := by
    have : (0 : ℝ) < ((k - j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  rw [div_le_one hden_pos]
  exact_mod_cast hnat

/-- For all `k ≥ 1` and `y > 0`, `0 < Z_k(ky, t0Smooth k y) < 1 + ky`. -/
theorem Z_k_smooth_bounds {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    0 < Z_k k ((k : ℝ) * y) (t0Smooth k y) ∧
    Z_k k ((k : ℝ) * y) (t0Smooth k y) < 1 + (k : ℝ) * y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < (k : ℝ) * y := mul_pos hk_pos hy
  have h1x : (0 : ℝ) < 1 + (k : ℝ) * y := by linarith
  have hs0 : t0Smooth k y / (1 + (k : ℝ) * y) = 1 / y := t0Smooth_div hy
  unfold Z_k
  rw [hs0]
  set S : ℝ := ∑ j ∈ Finset.Icc 1 k, (k.factorial : ℝ) / (((k - j).factorial : ℝ) * (t0Smooth k y) ^ j)
  have hS_nn : 0 ≤ S := by
    refine Finset.sum_nonneg fun j _ => ?_
    have ht0 : 0 < t0Smooth k y := by unfold t0Smooth; positivity
    have hfac : (0 : ℝ) < ((k - j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hS_lt : S < (k : ℝ) * y := by
    set q : ℝ := (k : ℝ) * y / (1 + (k : ℝ) * y)
    have hq0 : 0 < q := div_pos hx_pos h1x
    have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one h1x]; linarith
    have hterm_le : ∀ j ∈ Finset.Icc 1 k,
        (k.factorial : ℝ) / (((k - j).factorial : ℝ) * (t0Smooth k y) ^ j) ≤ q ^ j := by
      intro j hj
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hrew : (k.factorial : ℝ) / (((k - j).factorial : ℝ) * (t0Smooth k y) ^ j) =
          ((k.factorial : ℝ) / (((k - j).factorial : ℝ) * (k : ℝ) ^ j)) * q ^ j := by
        unfold t0Smooth; dsimp [q]
        have hfac : ((k - j).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        rw [div_pow, div_pow, mul_pow]
        field_simp [hy.ne', h1x.ne', hk_pos.ne', hfac]
      rw [hrew]
      have h1 := descFactorial_div_pow_le_one hk hjk
      have hq_nn : 0 ≤ q ^ j := by positivity
      nlinarith
    have hsum_le : S ≤ ∑ j ∈ Finset.Icc 1 k, q ^ j := Finset.sum_le_sum hterm_le
    have hgeom : ∑ j ∈ Finset.Icc 1 k, q ^ j = q * (1 - q ^ k) / (1 - q) := by
      have hshift : ∑ j ∈ Finset.Icc 1 k, q ^ j = ∑ i ∈ Finset.range k, q * q ^ i := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
      rw [hshift, ← Finset.mul_sum, geom_sum_eq hq1.ne]
      have hne1 : q - 1 ≠ 0 := by linarith
      have hne2 : 1 - q ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    have hq_div : q / (1 - q) = (k : ℝ) * y := by
      dsimp [q]; field_simp [h1x.ne']; ring
    have hlt_geom : q * (1 - q ^ k) / (1 - q) < (k : ℝ) * y := by
      rw [← hq_div]
      have hqk : 0 < q ^ k := by positivity
      have hnum : q * (1 - q ^ k) < q := by nlinarith
      exact div_lt_div_of_pos_right hnum (by linarith)
    linarith
  have hexp_pos : 0 < Real.exp (-(1 / y)) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-(1 / y)) < 1 := by
    have h1y : 0 < 1 / y := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  constructor
  · have : (k : ℝ) * y * Real.exp (-(1 / y)) < (k : ℝ) * y := by nlinarith
    nlinarith
  · nlinarith

/-- For all `k ≥ 1` and `y > 0`, `B_k(k, y) < g_k(k, y, t0Smooth k y)`. -/
theorem B_k_lt_g_k_smooth {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    B_k (k : ℝ) y < g_k k y (t0Smooth k y) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ := Z_k_smooth_bounds hk hy
  have hlog : Real.log (Z_k k ((k : ℝ) * y) (t0Smooth k y)) < Real.log (1 + (k : ℝ) * y) :=
    Real.log_lt_log hZ.1 hZ.2
  unfold B_k g_k Phi_k D_fn
  rw [t0Smooth_div hy]
  have halg :
      (k : ℝ) * y * (1 - Real.exp (-(1 / y))) + (k : ℝ) * E1 (1 / y) -
        ((k : ℝ) * y - Real.log (1 + (k : ℝ) * y)) * ((1 + y) / (y ^ 2 + y + 1)) -
        Real.log (1 + (k : ℝ) * y) =
      (k : ℝ) * (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) + E1 (1 / y)) -
        (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + (k : ℝ) * y) := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    field_simp [hq]; ring
  have hdiv : ((k : ℝ) * y - Real.log (1 + (k : ℝ) * y)) / (1 + rOfY y) =
      ((k : ℝ) * y - Real.log (1 + (k : ℝ) * y)) * ((1 + y) / (y ^ 2 + y + 1)) := by
    rw [div_eq_mul_one_div, one_div_one_add_rOfY hy]
  rw [hdiv]
  linarith

/-- Derivative `∂B_k / ∂k = dB_k k y`. -/
lemma hasDerivAt_B_k {k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => B_k t y) (dB_k k y) k := by
  unfold B_k dB_k
  have h1 : HasDerivAt (fun t : ℝ => t * (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) + E1 (1 / y)))
      (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) + E1 (1 / y)) k := by
    simpa using (hasDerivAt_id k).mul_const (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) + E1 (1 / y))
  have h1ky : (1 + k * y : ℝ) ≠ 0 := by positivity
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t * y)) (y / (1 + k * y)) k := by
    have hlin : HasDerivAt (fun t : ℝ => 1 + t * y) y k := by
      simpa using ((hasDerivAt_id k).mul_const y).const_add 1
    exact hlin.log h1ky
  have h2 := hlog.const_mul (y ^ 2 / (y ^ 2 + y + 1))
  convert h1.sub h2 using 1
  have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
  field_simp [hq, h1ky]; ring

/-- Monotonicity of `dB_k` in `k`: for `4 ≤ k` and `y > 0`, `dB_k 4 y ≤ dB_k k y`. -/
lemma dB_k_ge_dB_4 {k y : ℝ} (hk : 4 ≤ k) (hy : 0 < y) : dB_k 4 y ≤ dB_k k y := by
  unfold dB_k
  have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by positivity
  have h4y : (1 + 4 * y : ℝ) ≠ 0 := by positivity
  have hky : (1 + k * y : ℝ) ≠ 0 := by positivity
  have hfrac : 4 / (1 + 4 * y) ≤ k / (1 + k * y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hrew4 : 4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y)) =
      (y ^ 4 / (y ^ 2 + y + 1)) * (4 / (1 + 4 * y)) := by field_simp [hq, h4y]
  have hrewk : k * y ^ 4 / ((y ^ 2 + y + 1) * (1 + k * y)) =
      (y ^ 4 / (y ^ 2 + y + 1)) * (k / (1 + k * y)) := by field_simp [hq, hky]
  rw [hrew4, hrewk]
  have hc : 0 ≤ y ^ 4 / (y ^ 2 + y + 1) := by positivity
  nlinarith

/-- Helper upper bounds on `y * e^{-1/y} - E₁(1/y)` via Padé and small-`s`. -/
lemma ye_sub_E1_lt_pade3 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < expNegUb6Fn (1 / y) * (y - padeR3 (1 / y)) := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_exp_mul_padeR3 hs
  have hexp := exp_neg_lt_expNegUb hs 6
  have hdiff_pos : 0 < y - padeR3 (1 / y) := by
    unfold padeR3
    have h1 : (1 / y) ^ 3 + 9 * (1 / y) ^ 2 + 18 * (1 / y) + 6 ≠ 0 := by positivity
    have hEq : y - ((1 / y) ^ 2 + 8 * (1 / y) + 11) / ((1 / y) ^ 3 + 9 * (1 / y) ^ 2 + 18 * (1 / y) + 6) =
        y * (6 * y ^ 3 + 7 * y ^ 2 + y) / (6 * y ^ 3 + 18 * y ^ 2 + 9 * y + 1) := by
      field_simp [hy.ne', h1]; ring
    rw [hEq]; positivity
  have h1 : y * Real.exp (-(1 / y)) - E1 (1 / y) < Real.exp (-(1 / y)) * (y - padeR3 (1 / y)) := by linarith
  have h2 : Real.exp (-(1 / y)) * (y - padeR3 (1 / y)) < expNegUb6Fn (1 / y) * (y - padeR3 (1 / y)) :=
    mul_lt_mul_of_pos_right hexp hdiff_pos
  linarith

lemma ye_sub_E1_lt_pade5_8 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < expNegUb8Fn (1 / y) * (y - padeR5 (1 / y)) := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_exp_mul_padeR5 hs
  have hexp := exp_neg_lt_expNegUb hs 8
  have hdiff_pos : 0 < y - padeR5 (1 / y) := by
    unfold padeR5
    have h1 : (1 / y) ^ 5 + 25 * (1 / y) ^ 4 + 200 * (1 / y) ^ 3 + 600 * (1 / y) ^ 2 + 600 * (1 / y) + 120 ≠ 0 := by
      positivity
    have hEq : y - ((1 / y) ^ 4 + 24 * (1 / y) ^ 3 + 177 * (1 / y) ^ 2 + 444 * (1 / y) + 274) /
        ((1 / y) ^ 5 + 25 * (1 / y) ^ 4 + 200 * (1 / y) ^ 3 + 600 * (1 / y) ^ 2 + 600 * (1 / y) + 120) =
        y * (120 * y ^ 5 + 326 * y ^ 4 + 156 * y ^ 3 + 23 * y ^ 2 + y) /
          (120 * y ^ 5 + 600 * y ^ 4 + 600 * y ^ 3 + 200 * y ^ 2 + 25 * y + 1) := by
      field_simp [hy.ne', h1]; ring
    rw [hEq]; positivity
  have h1 : y * Real.exp (-(1 / y)) - E1 (1 / y) < Real.exp (-(1 / y)) * (y - padeR5 (1 / y)) := by linarith
  have h2 : Real.exp (-(1 / y)) * (y - padeR5 (1 / y)) < expNegUb8Fn (1 / y) * (y - padeR5 (1 / y)) :=
    mul_lt_mul_of_pos_right hexp hdiff_pos
  linarith

lemma ye_sub_E1_lt_pade5_10 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < expNegUb10Fn (1 / y) * (y - padeR5 (1 / y)) := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_exp_mul_padeR5 hs
  have hexp := exp_neg_lt_expNegUb hs 10
  have hdiff_pos : 0 < y - padeR5 (1 / y) := by
    unfold padeR5
    have h1 : (1 / y) ^ 5 + 25 * (1 / y) ^ 4 + 200 * (1 / y) ^ 3 + 600 * (1 / y) ^ 2 + 600 * (1 / y) + 120 ≠ 0 := by
      positivity
    have hEq : y - ((1 / y) ^ 4 + 24 * (1 / y) ^ 3 + 177 * (1 / y) ^ 2 + 444 * (1 / y) + 274) /
        ((1 / y) ^ 5 + 25 * (1 / y) ^ 4 + 200 * (1 / y) ^ 3 + 600 * (1 / y) ^ 2 + 600 * (1 / y) + 120) =
        y * (120 * y ^ 5 + 326 * y ^ 4 + 156 * y ^ 3 + 23 * y ^ 2 + y) /
          (120 * y ^ 5 + 600 * y ^ 4 + 600 * y ^ 3 + 200 * y ^ 2 + 25 * y + 1) := by
      field_simp [hy.ne', h1]; ring
    rw [hEq]; positivity
  have h1 : y * Real.exp (-(1 / y)) - E1 (1 / y) < Real.exp (-(1 / y)) * (y - padeR5 (1 / y)) := by linarith
  have h2 : Real.exp (-(1 / y)) * (y - padeR5 (1 / y)) < expNegUb10Fn (1 / y) * (y - padeR5 (1 / y)) :=
    mul_lt_mul_of_pos_right hexp hdiff_pos
  linarith

lemma ye_sub_E1_lt_small2 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < yeSmall2Fn (1 / y) - Real.log y := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_smalls_order2 hs
  have hexp := exp_neg_lt_even2 hs
  have hlog : Real.log (1 / y) = -Real.log y := by rw [one_div, Real.log_inv]
  rw [hlog] at hE
  unfold yeSmall2Fn
  have hy_eq : (1 - 1 / y + (1 / y) ^ 2 / 2) / (1 / y) = y * (1 - 1 / y + (1 / y) ^ 2 / 2) := by
    field_simp [hy.ne']
  rw [hy_eq]
  have hm : y * Real.exp (-(1 / y)) < y * (1 - 1 / y + (1 / y) ^ 2 / 2) :=
    mul_lt_mul_of_pos_left hexp hy
  linarith

lemma ye_sub_E1_lt_small4 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < yeSmall4Fn (1 / y) - Real.log y := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_smalls_order4 hs
  have hexp := exp_neg_lt_even4 hs
  have hlog : Real.log (1 / y) = -Real.log y := by rw [one_div, Real.log_inv]
  rw [hlog] at hE
  unfold yeSmall4Fn
  have hy_eq : (1 - 1 / y + (1 / y) ^ 2 / 2 - (1 / y) ^ 3 / 6 + (1 / y) ^ 4 / 24) / (1 / y) =
      y * (1 - 1 / y + (1 / y) ^ 2 / 2 - (1 / y) ^ 3 / 6 + (1 / y) ^ 4 / 24) := by
    field_simp [hy.ne']
  rw [hy_eq]
  have hm : y * Real.exp (-(1 / y)) < y * (1 - 1 / y + (1 / y) ^ 2 / 2 - (1 / y) ^ 3 / 6 + (1 / y) ^ 4 / 24) :=
    mul_lt_mul_of_pos_left hexp hy
  linarith

/-! #### Regime 1a (`dB_k/dk ≥ dB_4 > 0`) & Regime 1b (`k ≥ 4`) Master Theorems -/

theorem regime1a_dB4_pos {y : ℝ} (hy : 0 < y) : 0 < dB_k 4 y := by
  unfold dB_k
  by_cases h2 : y ≤ 2
  · have hc := cert_01_1a_0_2 hy h2
    have he := ye_sub_E1_lt_pade3 hy
    linarith
  · push Not at h2
    by_cases h4 : y ≤ 4
    · have hc := cert_02_1a_2_4 (le_of_lt h2) h4
      have he := ye_sub_E1_lt_small2 hy
      have hlog : 6931 / 10000 + logLb2 ((y - 2) / 2) < Real.log y := by
        have hmul : Real.log y = Real.log 2 + Real.log (1 + (y - 2) / 2) := by
          rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
        rw [hmul]
        have h1 := log_two_gt
        have h2' := log_one_add_ge_logLb2 (u := (y - 2) / 2) (by linarith)
        linarith
      linarith
    · push Not at h4
      have hc := cert_03_1a_4_oo (le_of_lt h4)
      have he := ye_sub_E1_lt_small2 hy
      have hlog : 13862 / 10000 < Real.log y :=
        lt_of_lt_of_le log_four_gt (Real.log_le_log (by norm_num) (le_of_lt h4))
      linarith

theorem regime1a_B_k_ge_B_4 {k : ℕ} (hk : 4 ≤ k) {y : ℝ} (hy : 0 < y) :
    B_k 4 y ≤ B_k (k : ℝ) y := by
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmono : MonotoneOn (fun t : ℝ => B_k t y) (Ici 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 4)
    · exact fun t ht => (hasDerivAt_B_k (by linarith [mem_Ici.mp ht]) hy).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hasDerivAt_B_k (by linarith [mem_Ioi.mp ht]) hy).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht4 : (4 : ℝ) ≤ t := le_of_lt (mem_Ioi.mp ht)
      rw [(hasDerivAt_B_k (by linarith) hy).deriv]
      exact le_of_lt (lt_of_lt_of_le (regime1a_dB4_pos hy) (dB_k_ge_dB_4 ht4 hy))
  exact hmono self_mem_Ici hk_r hk_r

theorem regime1b_B4_gt_rhs {y : ℝ} (hy : 0 < y) : rhs_target y < B_k 4 y := by
  unfold rhs_target B_k
  have hr_pos : 0 < rOfY y := by unfold rOfY; positivity
  have hq_pos : 0 < y ^ 2 / (y ^ 2 + y + 1) := by positivity
  by_cases h1 : y ≤ 1 / 2
  · have hc := cert_05_1b_0_half hy h1
    have he := ye_sub_E1_lt_pade3 hy
    have hl1 := log_one_add_lt_logUb2 (u := 4 * y) (by linarith)
    have hl2 := log_one_add_lt_logUb0 (u := rOfY y ^ 2) (by positivity)
    unfold logUb0 at hl2
    have hmul : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 4 * y) <
        (y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (4 * y) := mul_lt_mul_of_pos_left hl1 hq_pos
    linarith
  · push Not at h1
    by_cases h2 : y ≤ 2
    · have hc : 0 < (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn (1 / y) * (y - padeR5 (1 / y)))) -
          ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (4 * y))) - ((1 / 2 : ℝ) * logUb2 (rOfY y ^ 2))) := by
        by_cases h11 : y ≤ 1
        · exact cert_06_1b_half_1 (le_of_lt h1) h11
        · exact cert_07_1b_1_2 (le_of_lt (not_le.mp h11)) h2
      have he := ye_sub_E1_lt_pade5_8 hy
      have hl1 := log_one_add_lt_logUb2 (u := 4 * y) (by linarith)
      have hl2 := log_one_add_lt_logUb2 (u := rOfY y ^ 2) (by positivity)
      have hmul : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 4 * y) <
          (y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (4 * y) := mul_lt_mul_of_pos_left hl1 hq_pos
      linarith
    · push Not at h2
      have hy2_gt : 1 + rOfY y ^ 2 < y ^ 2 := by
        have h := cert_04_lemma_y2_gt_1_add_r2 (le_of_lt h2); linarith
      have hrhs_lt : (1 / 2 : ℝ) * Real.log (1 + rOfY y ^ 2) < Real.log y := by
        have h := Real.log_lt_log (by positivity) hy2_gt
        rw [Real.log_pow] at h; push_cast at h; linarith
      have hlog4y : Real.log (1 + 4 * y) < Real.log y + 13863 / 10000 + 1 / (4 * y) := by
        have hmul : Real.log (1 + 4 * y) = Real.log y + Real.log 4 + Real.log (1 + 1 / (4 * y)) := by
          rw [← Real.log_mul hy.ne' (by norm_num), ← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp [hy.ne']; ring
        rw [hmul]
        have h4 := log_four_lt
        have hu := log_one_add_lt_logUb0 (u := 1 / (4 * y)) (by positivity)
        unfold logUb0 at hu; linarith
      have hc3_pos : 0 < 3 - y ^ 2 / (y ^ 2 + y + 1) := by
        have hq : 0 < y ^ 2 + y + 1 := by positivity
        rw [sub_pos, div_lt_iff₀ hq]; nlinarith
      by_cases h8 : y ≤ 8
      · have hc : 0 < (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn (1 / y)) +
            ((3 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 ((y - 2) / 2)))) -
            ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) := by
          by_cases h4 : y ≤ 4
          · exact cert_08_1b_2_4 (le_of_lt h2) h4
          · exact cert_09_1b_4_8 (le_of_lt (not_le.mp h4)) h8
        have he := ye_sub_E1_lt_small4 hy
        have hlogy : 6931 / 10000 + logLb2 ((y - 2) / 2) < Real.log y := by
          have hmul : Real.log y = Real.log 2 + Real.log (1 + (y - 2) / 2) := by
            rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
          rw [hmul]
          have h1 := log_two_gt
          have h2' := log_one_add_ge_logLb2 (u := (y - 2) / 2) (by linarith)
          linarith
        have hm1 : (3 - y ^ 2 / (y ^ 2 + y + 1)) * (6931 / 10000 + logLb2 ((y - 2) / 2)) <
            (3 - y ^ 2 / (y ^ 2 + y + 1)) * Real.log y := mul_lt_mul_of_pos_left hlogy hc3_pos
        have hm2 : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 4 * y) <
            (y ^ 2 / (y ^ 2 + y + 1)) * (Real.log y + 13863 / 10000 + 1 / (4 * y)) :=
          mul_lt_mul_of_pos_left hlog4y hq_pos
        linarith
      · push Not at h8
        have hc := cert_10_1b_8_oo (le_of_lt h8)
        have he := ye_sub_E1_lt_small2 hy
        have hlogy : 20794 / 10000 < Real.log y :=
          lt_of_lt_of_le log_eight_gt (Real.log_le_log (by norm_num) (le_of_lt h8))
        have hm1 : (3 - y ^ 2 / (y ^ 2 + y + 1)) * (20794 / 10000) <
            (3 - y ^ 2 / (y ^ 2 + y + 1)) * Real.log y := mul_lt_mul_of_pos_left hlogy hc3_pos
        have hm2 : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 4 * y) <
            (y ^ 2 / (y ^ 2 + y + 1)) * (Real.log y + 13863 / 10000 + 1 / (4 * y)) :=
          mul_lt_mul_of_pos_left hlog4y hq_pos
        linarith

/-- **Regime 1 Master Theorem (`k ≥ 4`):** for all `k ≥ 4` and all `y > 0`,
    `(1/2) log(1 + r(y)^2) < g_k(k, y, t0Smooth k y)`. -/
theorem scalar_gap_kge4 {k : ℕ} (hk : 4 ≤ k) {y : ℝ} (hy : 0 < y) :
    rhs_target y < g_k k y (t0Smooth k y) := by
  have h1 := regime1b_B4_gt_rhs hy
  have h2 := regime1a_B_k_ge_B_4 hk hy
  have h3 := B_k_lt_g_k_smooth (by omega : 1 ≤ k) hy
  linarith

/-! #### Regime 2 (`k = 3`, Exact `Z_3` & `Δ₃`) Master Theorem -/

lemma Z_3_smooth_eq {y : ℝ} (hy : 0 < y) :
    Z_k 3 ((3 : ℝ) * y) (t0Smooth 3 y) = (1 + 3 * y) * (1 - Real.exp (-(1 / y)) * Delta3 y) := by
  unfold Z_k t0Smooth Delta3
  have h1 : (1 + 3 * y : ℝ) ≠ 0 := by positivity
  have hs0 : (1 + 3 * y) / y / (1 + 3 * y) = 1 / y := by
    field_simp [hy.ne', h1]
  have hsum : ∑ j ∈ Finset.Icc 1 3, ((3 : ℕ).factorial : ℝ) / ((((3 - j : ℕ).factorial : ℝ)) * ((1 + (3 : ℕ) * y) / y) ^ j) =
      6 / (2 * ((1 + 3 * y) / y)) + 6 / (1 * ((1 + 3 * y) / y) ^ 2) + 6 / (1 * ((1 + 3 * y) / y) ^ 3) := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [Nat.factorial]
    ring
  rw [hsum]
  push_cast
  rw [hs0]
  field_simp [hy.ne', h1]
  ring

theorem scalar_gap_k3 {y : ℝ} (hy : 0 < y) : rhs_target y < g_k 3 y (t0Smooth 3 y) := by
  have hZ3 : Z_k 3 ((3 : ℝ) * y) (t0Smooth 3 y) = (1 + 3 * y) * (1 - Real.exp (-(1 / y)) * Delta3 y) :=
    Z_3_smooth_eq hy
  have hD_pos : 0 < Delta3 y := cert_11_lemma_Delta3_pos hy
  have hD_lt1 : Delta3 y < 1 := by have := cert_12_lemma_Delta3_lt_one (le_of_lt hy); linarith
  have hexp_pos : 0 < Real.exp (-(1 / y)) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-(1 / y)) < 1 := by
    have h1y : 0 < 1 / y := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  set z : ℝ := Real.exp (-(1 / y)) * Delta3 y
  have hz0 : 0 < z := mul_pos hexp_pos hD_pos
  have hz1 : z < 1 := by dsimp [z]; nlinarith
  have hg3_eq : g_k 3 y (t0Smooth 3 y) = B_k 3 y - Real.log (1 - z) := by
    unfold g_k Phi_k D_fn B_k
    rw [t0Smooth_div hy]
    push_cast
    rw [hZ3, Real.log_mul (by positivity) (by linarith)]
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    have hdiv : (3 * y - Real.log (1 + 3 * y)) / (1 + rOfY y) =
        (3 * y - Real.log (1 + 3 * y)) * ((1 + y) / (y ^ 2 + y + 1)) := by
      rw [div_eq_mul_one_div, one_div_one_add_rOfY hy]
    rw [hdiv]
    field_simp [hq]; ring
  rw [hg3_eq]
  unfold rhs_target B_k
  have hq_pos : 0 < y ^ 2 / (y ^ 2 + y + 1) := by positivity
  by_cases h1 : y ≤ 1 / 2
  · have hc := cert_13_2_0_half hy h1
    have hlogz : 0 < -Real.log (1 - z) := lt_trans hz0 (neg_log_one_sub_gt_1 hz0 hz1)
    have he := ye_sub_E1_lt_pade3 hy
    have hl1 := log_one_add_lt_logUb2 (u := 3 * y) (by linarith)
    have hl2 := log_one_add_lt_logUb0 (u := rOfY y ^ 2) (by unfold rOfY; positivity)
    unfold logUb0 at hl2
    have hmul : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 3 * y) <
        (y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (3 * y) := mul_lt_mul_of_pos_left hl1 hq_pos
    linarith only [hc, hlogz, he, hl2, hmul]
  · push Not at h1
    by_cases h2 : y ≤ 2
    · have hc : 0 < ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn (1 / y) * (y - padeR5 (1 / y)))) +
          ((expHalf2Fn (1 / y) * Delta3 y) + ((1 / 2 : ℝ) * ((expHalf2Fn (1 / y) * Delta3 y) * (expHalf2Fn (1 / y) * Delta3 y))))) -
          ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (3 * y))) - ((1 / 2 : ℝ) * logUb2 (rOfY y ^ 2))) := by
        by_cases h11 : y ≤ 1
        · exact cert_15_2_half_1 (le_of_lt h1) h11
        · exact cert_16_2_1_2 (le_of_lt (not_le.mp h11)) h2
      have hu_lo : (0 : ℝ) ≤ 1 / (2 * y) := by positivity
      have hu_hi : 1 / (2 * y) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hbase_pos : 0 < 1 - 1 / (2 * y) + (1 / (2 * y)) ^ 2 / 2 - (1 / (2 * y)) ^ 3 / 6 :=
        cert_14_lemma_exp_half_lb hu_lo hu_hi
      have hbase_lt : 1 - 1 / (2 * y) + (1 / (2 * y)) ^ 2 / 2 - (1 / (2 * y)) ^ 3 / 6 < Real.exp (-(1 / (2 * y))) :=
        exp_neg_gt_odd3 (by positivity)
      have hrew1 : 1 - 1 / y / 2 + (1 / y) ^ 2 / 8 - (1 / y) ^ 3 / 48 =
          1 - 1 / (2 * y) + (1 / (2 * y)) ^ 2 / 2 - (1 / (2 * y)) ^ 3 / 6 := by
        field_simp [hy.ne']; ring
      have hexp_pos_half : 0 < expHalf2Fn (1 / y) := by
        unfold expHalf2Fn; rw [hrew1]; exact sq_pos_of_pos hbase_pos
      have hexp_lb : expHalf2Fn (1 / y) < Real.exp (-(1 / y)) := by
        unfold expHalf2Fn
        have hrew2 : Real.exp (-(1 / y)) = Real.exp (-(1 / (2 * y))) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; field_simp [hy.ne']; ring
        rw [hrew1, hrew2]
        nlinarith
      set zlb := expHalf2Fn (1 / y) * Delta3 y
      have hzlb_pos : 0 < zlb := mul_pos hexp_pos_half hD_pos
      have hzlb_lt : zlb < z := mul_lt_mul_of_pos_right hexp_lb hD_pos
      have hlogz : zlb + (1 / 2 : ℝ) * (zlb * zlb) < -Real.log (1 - z) := by
        have h1' := neg_log_one_sub_gt_2 hz0 hz1
        nlinarith only [h1', hzlb_pos, hzlb_lt]
      have he := ye_sub_E1_lt_pade5_10 hy
      have hl1 := log_one_add_lt_logUb2 (u := 3 * y) (by linarith)
      have hl2 := log_one_add_lt_logUb2 (u := rOfY y ^ 2) (by unfold rOfY; positivity)
      have hmul : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 3 * y) <
          (y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (3 * y) := mul_lt_mul_of_pos_left hl1 hq_pos
      linarith only [hc, hlogz, he, hl2, hmul]
    · push Not at h2
      have hy2_gt : 1 + rOfY y ^ 2 < y ^ 2 := by
        have h := cert_04_lemma_y2_gt_1_add_r2 (le_of_lt h2); linarith only [h]
      have hlog3y : Real.log (1 + 3 * y) < Real.log y + 10987 / 10000 + 1 / (3 * y) := by
        have hmul : Real.log (1 + 3 * y) = Real.log y + Real.log 3 + Real.log (1 + 1 / (3 * y)) := by
          rw [← Real.log_mul hy.ne' (by norm_num), ← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp [hy.ne']; ring
        rw [hmul]
        have h3 := log_three_lt
        have hu := log_one_add_lt_logUb0 (u := 1 / (3 * y)) (by positivity)
        unfold logUb0 at hu; linarith only [h3, hu]
      have hc2_pos : 0 < 2 - y ^ 2 / (y ^ 2 + y + 1) := by
        have hq : 0 < y ^ 2 + y + 1 := by positivity
        rw [sub_pos, div_lt_iff₀ hq]; nlinarith only [hy]
      by_cases h16 : y ≤ 16
      · have hc : 0 < (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn (1 / y)) +
            (((expOdd3Fn (1 / y) * Delta3 y) + ((1 / 2 : ℝ) * ((expOdd3Fn (1 / y) * Delta3 y) * (expOdd3Fn (1 / y) * Delta3 y)))) +
              ((1 / 3 : ℝ) * (((expOdd3Fn (1 / y) * Delta3 y) * (expOdd3Fn (1 / y) * Delta3 y)) * (expOdd3Fn (1 / y) * Delta3 y))))) +
            ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2))) +
            ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 ((y - 2) / 2)))) -
            ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) := by
          by_cases h4 : y ≤ 4
          · exact cert_18_2_2_4 (le_of_lt h2) h4
          · by_cases h8 : y ≤ 8
            · exact cert_19_2_4_8 (le_of_lt (not_le.mp h4)) h8
            · exact cert_20_2_8_16 (le_of_lt (not_le.mp h8)) h16
        have hodd_pos : 0 < expOdd3Fn (1 / y) := cert_17_lemma_exp_inv_y_lb (le_of_lt h2)
        have hodd_lt : expOdd3Fn (1 / y) < Real.exp (-(1 / y)) := by
          unfold expOdd3Fn; exact exp_neg_gt_odd3 (by positivity)
        set z3 := expOdd3Fn (1 / y) * Delta3 y
        have hz3_pos : 0 < z3 := mul_pos hodd_pos hD_pos
        have hz3_lt : z3 < z := mul_lt_mul_of_pos_right hodd_lt hD_pos
        have hlogz : z3 + (1 / 2 : ℝ) * (z3 * z3) + (1 / 3 : ℝ) * ((z3 * z3) * z3) < -Real.log (1 - z) := by
          have h1' := neg_log_one_sub_gt_3 hz0 hz1
          have hsq : z3 ^ 2 < z ^ 2 := by nlinarith only [hz3_pos, hz3_lt]
          have hcu : z3 ^ 3 < z ^ 3 := by nlinarith only [hz3_pos, hz3_lt, hsq]
          linarith only [h1', hz3_lt, hsq, hcu]
        set dr : ℝ := (y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2
        have hdr0 : 0 < dr := div_pos (by linarith only [hy2_gt]) (by positivity)
        have hdr1 : dr < 1 := by
          dsimp [dr]; rw [div_lt_one (by positivity)]
          have hpos_r : 0 < 1 + rOfY y ^ 2 := by positivity
          linarith only [hpos_r]
        have hrhs_sharp : (1 / 2 : ℝ) * Real.log (1 + rOfY y ^ 2) < Real.log y - (1 / 2 : ℝ) * dr := by
          have h1mr : 1 - dr = (1 + rOfY y ^ 2) / y ^ 2 := by
            dsimp [dr]; field_simp [hy.ne']; ring
          have hlog_eq : Real.log (1 + rOfY y ^ 2) = 2 * Real.log y + Real.log (1 - dr) := by
            rw [h1mr, Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
          have hd_gt := neg_log_one_sub_gt_1 hdr0 hdr1
          linarith only [hlog_eq, hd_gt]
        have he := ye_sub_E1_lt_small4 hy
        have hlogy : 6931 / 10000 + logLb2 ((y - 2) / 2) < Real.log y := by
          have hmul : Real.log y = Real.log 2 + Real.log (1 + (y - 2) / 2) := by
            rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
          rw [hmul]
          have h1' := log_two_gt
          have h2' := log_one_add_ge_logLb2 (u := (y - 2) / 2) (by linarith)
          linarith only [h1', h2']
        have hm1 : (2 - y ^ 2 / (y ^ 2 + y + 1)) * (6931 / 10000 + logLb2 ((y - 2) / 2)) <
            (2 - y ^ 2 / (y ^ 2 + y + 1)) * Real.log y := mul_lt_mul_of_pos_left hlogy hc2_pos
        have hm2 : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 3 * y) <
            (y ^ 2 / (y ^ 2 + y + 1)) * (Real.log y + 10987 / 10000 + 1 / (3 * y)) :=
          mul_lt_mul_of_pos_left hlog3y hq_pos
        linarith only [hc, hlogz, hrhs_sharp, he, hm1, hm2]
      · push Not at h16
        have hc := cert_21_2_16_oo (le_of_lt h16)
        have hrhs_lt : (1 / 2 : ℝ) * Real.log (1 + rOfY y ^ 2) < Real.log y := by
          have h := Real.log_lt_log (by positivity) hy2_gt
          rw [Real.log_pow] at h; push_cast at h; linarith only [h]
        have hlogz : (1 - 1 / y) * Delta3 y < -Real.log (1 - z) := by
          have h1' := neg_log_one_sub_gt_1 hz0 hz1
          have hexp1 := exp_neg_gt_one_sub (s := 1 / y) (by positivity)
          have hmul : (1 - 1 / y) * Delta3 y < Real.exp (-(1 / y)) * Delta3 y :=
            mul_lt_mul_of_pos_right hexp1 hD_pos
          linarith only [h1', hmul]
        have he := ye_sub_E1_lt_small2 hy
        have hlogy : 27724 / 10000 < Real.log y := by
          have h16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
            have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            rw [this, Real.log_pow]; ring
          have hle := Real.log_le_log (by norm_num) (le_of_lt h16)
          linarith only [h16_eq, hle, log_two_gt]
        have hm1 : (2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000) <
            (2 - y ^ 2 / (y ^ 2 + y + 1)) * Real.log y := mul_lt_mul_of_pos_left hlogy hc2_pos
        have hm2 : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 3 * y) <
            (y ^ 2 / (y ^ 2 + y + 1)) * (Real.log y + 10987 / 10000 + 1 / (3 * y)) :=
          mul_lt_mul_of_pos_left hlog3y hq_pos
        linarith only [hc, hrhs_lt, hlogz, he, hm1, hm2]

/-! #### Regime 3 (`k = 2`, Magic Cutoff `v = √(1 + 4y) ∈ (1, ∞)`, `Z_2 ≡ 1 + 2y`) Master Theorem -/

lemma magic_identities {v : ℝ} (hv : 1 < v) :
    t0Magic (yOfV v) = 2 / (v - 1) ∧
    t0Magic (yOfV v) / (1 + 2 * yOfV v) = s0OfV v ∧
    Z_k 2 (2 * yOfV v) (t0Magic (yOfV v)) = 1 + 2 * yOfV v ∧
    rOfY (yOfV v) / (1 + rOfY (yOfV v)) = rrOfV v ∧
    1 + 2 * yOfV v = (v ^ 2 + 1) / 2 := by
  have hv1 : (v - 1 : ℝ) ≠ 0 := by linarith
  have hv2 : (v ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have hrad : 1 + 4 * yOfV v = v ^ 2 := by unfold yOfV; ring
  have ht0 : t0Magic (yOfV v) = 2 / (v - 1) := by
    unfold t0Magic; rw [hrad, Real.sqrt_sq (by linarith)]
  have h12y : 1 + 2 * yOfV v = (v ^ 2 + 1) / 2 := by unfold yOfV; ring
  have hs0 : t0Magic (yOfV v) / (1 + 2 * yOfV v) = s0OfV v := by
    rw [ht0, h12y]; unfold s0OfV; field_simp [hv1, hv2]; ring
  have hZ2 : Z_k 2 (2 * yOfV v) (t0Magic (yOfV v)) = 1 + 2 * yOfV v := by
    unfold Z_k; rw [ht0]
    have hsum : ∑ j ∈ Finset.Icc 1 2, ((2 : ℕ).factorial : ℝ) / (((2 - j).factorial : ℝ) * (2 / (v - 1)) ^ j) =
        2 * yOfV v := by
      rw [show Finset.Icc 1 2 = {1, 2} by decide]
      unfold yOfV
      simp [Nat.factorial]
      field_simp [hv1]; ring
    rw [hsum, sub_self, mul_zero, add_zero]
  have hrr : rOfY (yOfV v) / (1 + rOfY (yOfV v)) = rrOfV v := by
    have hy_pos : 0 < yOfV v := by unfold yOfV; nlinarith
    rw [rOfY_div_one_add hy_pos]; unfold yOfV rrOfV
    have hq_rew : ((v ^ 2 - 1) / 4) ^ 2 + (v ^ 2 - 1) / 4 + 1 = (v ^ 4 + 2 * v ^ 2 + 13) / 16 := by ring
    rw [hq_rew]
    have hq2 : v ^ 4 + 2 * v ^ 2 + 13 ≠ 0 := by positivity
    field_simp [hq2]; ring
  exact ⟨ht0, hs0, hZ2, hrr, h12y⟩

lemma g2_magic_eq {v : ℝ} (hv : 1 < v) :
    g_k 2 (yOfV v) (t0Magic (yOfV v)) =
      (2 * yOfV v - Real.log (1 + 2 * yOfV v)) * rrOfV v +
        2 * (E1 (s0OfV v) - yOfV v * Real.exp (-s0OfV v)) := by
  obtain ⟨_, hs0, hZ2, hrr, _⟩ := magic_identities hv
  have hy_pos : 0 < yOfV v := by unfold yOfV; nlinarith
  have hr_pos : 0 < rOfY (yOfV v) := by unfold rOfY; positivity
  unfold g_k Phi_k D_fn
  push_cast
  rw [hs0, hZ2]
  have h1r : 1 - 1 / (1 + rOfY (yOfV v)) = rrOfV v := by
    rw [← hrr]; field_simp [show (1 + rOfY (yOfV v) : ℝ) ≠ 0 by linarith]; ring
  have hdiv : (2 * yOfV v - Real.log (1 + 2 * yOfV v)) / (1 + rOfY (yOfV v)) =
      (2 * yOfV v - Real.log (1 + 2 * yOfV v)) * (1 - rrOfV v) := by
    rw [← h1r]; field_simp [show (1 + rOfY (yOfV v) : ℝ) ≠ 0 by linarith]; ring
  rw [hdiv]; ring

theorem scalar_gap_k2_of_v {v : ℝ} (hv : 1 < v) :
    rhs_target (yOfV v) < g_k 2 (yOfV v) (t0Magic (yOfV v)) := by
  rw [g2_magic_eq hv]
  unfold rhs_target
  have hy_pos : 0 < yOfV v := by unfold yOfV; nlinarith
  have hr_pos : 0 < rOfY (yOfV v) := by unfold rOfY; positivity
  have hrr_pos : 0 < rrOfV v := by
    unfold rrOfV; exact div_pos (sq_pos_of_pos (by nlinarith)) (by positivity)
  have hs0_pos : 0 < s0OfV v := by unfold s0OfV; apply div_pos (by norm_num) (mul_pos (by linarith) (by positivity))
  by_cases h32 : v ≤ 3 / 2
  · have hc := cert_24_3_1_3half hv h32
    have hyR4 : 0 < yOfV v - padeR4 (s0OfV v) := cert_22_lemma_y_gt_R4 hv
    have hE := E1_gt_exp_mul_padeR4 hs0_pos
    have hexp := exp_neg_lt_expNegUb hs0_pos 6
    have hye : yOfV v * Real.exp (-s0OfV v) - E1 (s0OfV v) <
        expNegUb6Fn (s0OfV v) * (yOfV v - padeR4 (s0OfV v)) := by
      have h1 : yOfV v * Real.exp (-s0OfV v) - E1 (s0OfV v) <
          Real.exp (-s0OfV v) * (yOfV v - padeR4 (s0OfV v)) := by linarith
      have h2 : Real.exp (-s0OfV v) * (yOfV v - padeR4 (s0OfV v)) <
          expNegUb6Fn (s0OfV v) * (yOfV v - padeR4 (s0OfV v)) := mul_lt_mul_of_pos_right hexp hyR4
      linarith
    have hl1 := log_one_add_lt_logUb2 (u := 2 * yOfV v) (by linarith)
    have hl2 := log_one_add_lt_logUb0 (u := rOfY (yOfV v) ^ 2) (by positivity)
    unfold logUb0 at hl2
    have hmul : (2 * yOfV v - logUb2 (2 * yOfV v)) * rrOfV v <
        (2 * yOfV v - Real.log (1 + 2 * yOfV v)) * rrOfV v :=
      mul_lt_mul_of_pos_right (by linarith) hrr_pos
    linarith
  · push Not at h32
    by_cases h2 : v ≤ 2
    · have hc := cert_25_3_3half_2 (le_of_lt h32) h2
      have hyR5 : 0 < yOfV v - padeR5 (s0OfV v) := cert_23_lemma_y_gt_R5 hv
      have hE := E1_gt_exp_mul_padeR5 hs0_pos
      have hexp := exp_neg_lt_expNegUb hs0_pos 8
      have hye : yOfV v * Real.exp (-s0OfV v) - E1 (s0OfV v) <
          expNegUb8Fn (s0OfV v) * (yOfV v - padeR5 (s0OfV v)) := by
        have h1 : yOfV v * Real.exp (-s0OfV v) - E1 (s0OfV v) <
            Real.exp (-s0OfV v) * (yOfV v - padeR5 (s0OfV v)) := by linarith
        have h2' : Real.exp (-s0OfV v) * (yOfV v - padeR5 (s0OfV v)) <
            expNegUb8Fn (s0OfV v) * (yOfV v - padeR5 (s0OfV v)) := mul_lt_mul_of_pos_right hexp hyR5
        linarith
      have hl1 := log_one_add_lt_logUb2 (u := 2 * yOfV v) (by linarith)
      have hl2 := log_one_add_lt_logUb2 (u := rOfY (yOfV v) ^ 2) (by positivity)
      have hmul : (2 * yOfV v - logUb2 (2 * yOfV v)) * rrOfV v <
          (2 * yOfV v - Real.log (1 + 2 * yOfV v)) * rrOfV v :=
        mul_lt_mul_of_pos_right (by linarith) hrr_pos
      linarith
    · push Not at h2
      -- On `[2, ∞)`: combine all logs via `d2OfV v ∈ (0, 1)`
      have hd2_pos : 0 < d2OfV v := cert_26_lemma_d2_pos (le_of_lt h2)
      have hd2_lt1 : d2OfV v < 1 := by
        unfold d2OfV; have : 0 < 16 * (1 + rOfY (yOfV v) ^ 2) / (v ^ 2 + 1) ^ 2 := by positivity
        linarith
      have hlogs_eq :
          -2 * Real.log (s0OfV v) - rrOfV v * Real.log (1 + 2 * yOfV v) - (1 / 2 : ℝ) * Real.log (1 + rOfY (yOfV v) ^ 2) =
          2 * Real.log (v - 1) + (1 - rrOfV v) * Real.log (v ^ 2 + 1) - (2 - rrOfV v) * Real.log 2 -
            (1 / 2 : ℝ) * Real.log (1 - d2OfV v) := by
        have hs0_log : Real.log (s0OfV v) = 2 * Real.log 2 - Real.log (v - 1) - Real.log (v ^ 2 + 1) := by
          unfold s0OfV
          rw [Real.log_div (by norm_num) (mul_pos (by linarith) (by positivity)).ne',
              Real.log_mul (by linarith) (by positivity)]
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            have : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [this, Real.log_pow]; ring
          linarith
        have h12y_log : Real.log (1 + 2 * yOfV v) = Real.log (v ^ 2 + 1) - Real.log 2 := by
          rw [(magic_identities hv).2.2.2.2, Real.log_div (by positivity) (by norm_num)]
        have hr2_log : Real.log (1 + rOfY (yOfV v) ^ 2) =
            2 * Real.log (v ^ 2 + 1) - 4 * Real.log 2 + Real.log (1 - d2OfV v) := by
          have h1md : 1 - d2OfV v = 16 * (1 + rOfY (yOfV v) ^ 2) / (v ^ 2 + 1) ^ 2 := by
            unfold d2OfV; ring
          rw [h1md, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
              Real.log_pow]
          have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
            have : (16 : ℝ) = 2 ^ 4 := by norm_num
            rw [this, Real.log_pow]; ring
          push_cast; linarith
        linear_combination -2 * hs0_log - rrOfV v * h12y_log - (1 / 2 : ℝ) * hr2_log
      have h1_sub_rr_pos : 0 < 1 - rrOfV v := by
        unfold rrOfV; rw [sub_pos, div_lt_one (by positivity)]; nlinarith [sq_nonneg (v ^ 2 - 1)]
      have h2_sub_rr_pos : 0 < 2 - rrOfV v := by linarith only [h1_sub_rr_pos]
      have hlog2_mul : (2 - rrOfV v) * Real.log 2 < (2 - rrOfV v) * (6932 / 10000) :=
        mul_lt_mul_of_pos_left log_two_lt h2_sub_rr_pos
      have hd2_sharp : logLb3 (d2OfV v / (1 - d2OfV v)) < -Real.log (1 - d2OfV v) := by
        have h1 : 1 + d2OfV v / (1 - d2OfV v) = (1 - d2OfV v)⁻¹ := by
          have hne : (1 - d2OfV v : ℝ) ≠ 0 := by linarith only [hd2_lt1]
          field_simp [hne]; ring
        have hlt := log_one_add_gt_logLb3 (u := d2OfV v / (1 - d2OfV v)) (div_pos hd2_pos (by linarith only [hd2_lt1]))
        rwa [h1, Real.log_inv] at hlt
      have hd2_poly : d2OfV v + (1 / 2 : ℝ) * (d2OfV v * d2OfV v) < -Real.log (1 - d2OfV v) := by
        have h := neg_log_one_sub_gt_2 hd2_pos hd2_lt1; linarith only [h]
      have he4 : e1Small4Fn (s0OfV v) - yOfV v * expEven4Fn (s0OfV v) <
          E1 (s0OfV v) + Real.log (s0OfV v) - yOfV v * Real.exp (-s0OfV v) := by
        have h1 := E1_gt_smalls_order4 hs0_pos
        have h2' := exp_neg_lt_even4 hs0_pos
        have hm := mul_lt_mul_of_pos_left h2' hy_pos
        unfold e1Small4Fn expEven4Fn; linarith only [h1, hm]
      have he2 : e1Small2Fn (s0OfV v) - yOfV v * expEven2Fn (s0OfV v) <
          E1 (s0OfV v) + Real.log (s0OfV v) - yOfV v * Real.exp (-s0OfV v) := by
        have h1 := E1_gt_smalls_order2 hs0_pos
        have h2' := exp_neg_lt_even2 hs0_pos
        have hm := mul_lt_mul_of_pos_left h2' hy_pos
        unfold e1Small2Fn expEven2Fn; linarith only [h1, hm]
      by_cases h3 : v ≤ 3
      · have hc := cert_27_3_2_3 (le_of_lt h2) h3
        have hlv1 : logLb3 (v - 2) ≤ Real.log (v - 1) := by
          have h := log_one_add_ge_logLb3 (u := v - 2) (by linarith only [h2])
          rwa [show (1 : ℝ) + (v - 2) = v - 1 by ring] at h
        have hlv2 : 16094 / 10000 + logLb3 ((v ^ 2 - 4) / 5) < Real.log (v ^ 2 + 1) := by
          have hmul : Real.log (v ^ 2 + 1) = Real.log 5 + Real.log (1 + (v ^ 2 - 4) / 5) := by
            rw [← Real.log_mul (by norm_num) (by nlinarith only [h2])]; congr 1; ring
          rw [hmul]
          have h5 := log_five_gt
          have hlb := log_one_add_ge_logLb3 (u := (v ^ 2 - 4) / 5) (by nlinarith only [h2])
          linarith only [h5, hlb]
        have hmul2 := mul_lt_mul_of_pos_left hlv2 h1_sub_rr_pos
        linarith only [hc, hlogs_eq, hlog2_mul, hd2_sharp, he4, hlv1, hmul2]
      · push Not at h3
        by_cases h5 : v ≤ 5
        · have hc : 0 < (((((((2 * yOfV v) * rrOfV v) + ((2 : ℝ) * (e1Small4Fn (s0OfV v) - (yOfV v * expEven4Fn (s0OfV v))))) -
              ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 (d2OfV v / (1 - d2OfV v)))) +
              ((2 : ℝ) * ((6931 / 10000 : ℝ) + logLb3 ((v - 3) / 2)))) +
              ((1 - rrOfV v) * ((23025 / 10000 : ℝ) + logLb3 ((v ^ 2 - 9) / 10)))) := by
            by_cases h4 : v ≤ 4
            · exact cert_28_3_3_4 (le_of_lt h3) h4
            · exact cert_29_3_4_5 (le_of_lt (not_le.mp h4)) h5
          have hlv1 : 6931 / 10000 + logLb3 ((v - 3) / 2) < Real.log (v - 1) := by
            have hmul : Real.log (v - 1) = Real.log 2 + Real.log (1 + (v - 3) / 2) := by
              rw [← Real.log_mul (by norm_num) (by linarith only [h3])]; congr 1; ring
            rw [hmul]
            have hlb := log_one_add_ge_logLb3 (u := (v - 3) / 2) (by linarith only [h3])
            linarith only [hlb, log_two_gt]
          have hlv2 : 23025 / 10000 + logLb3 ((v ^ 2 - 9) / 10) < Real.log (v ^ 2 + 1) := by
            have hmul : Real.log (v ^ 2 + 1) = Real.log 10 + Real.log (1 + (v ^ 2 - 9) / 10) := by
              rw [← Real.log_mul (by norm_num) (by nlinarith only [h3])]; congr 1; ring
            rw [hmul]
            have hlb := log_one_add_ge_logLb3 (u := (v ^ 2 - 9) / 10) (by nlinarith only [h3])
            linarith only [hlb, log_ten_gt]
          have hmul2 := mul_lt_mul_of_pos_left hlv2 h1_sub_rr_pos
          linarith only [hc, hlogs_eq, hlog2_mul, hd2_sharp, he4, hlv1, hmul2]
        · push Not at h5
          by_cases h10 : v ≤ 10
          · have hc := cert_30_3_5_10 (le_of_lt h5) h10
            have hlv1 : logLb3 (v - 2) ≤ Real.log (v - 1) := by
              have h := log_one_add_ge_logLb3 (u := v - 2) (by linarith only [h2])
              rwa [show (1 : ℝ) + (v - 2) = v - 1 by ring] at h
            have hlv2 : 16094 / 10000 + logLb3 ((v ^ 2 - 4) / 5) < Real.log (v ^ 2 + 1) := by
              have hmul : Real.log (v ^ 2 + 1) = Real.log 5 + Real.log (1 + (v ^ 2 - 4) / 5) := by
                rw [← Real.log_mul (by norm_num) (by nlinarith only [h2])]; congr 1; ring
              rw [hmul]
              have hlb := log_one_add_ge_logLb3 (u := (v ^ 2 - 4) / 5) (by nlinarith only [h2])
              linarith only [hlb, log_five_gt]
            have hmul2 := mul_lt_mul_of_pos_left hlv2 h1_sub_rr_pos
            linarith only [hc, hlogs_eq, hlog2_mul, hd2_poly, he4, hlv1, hmul2]
          · push Not at h10
            have hc := cert_31_3_10_oo (le_of_lt h10)
            have hlv1 : 43944 / 10000 < 2 * Real.log (v - 1) := by
              have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
                have : (9 : ℝ) = 3 ^ 2 := by norm_num
                rw [this, Real.log_pow]; ring
              have hle := Real.log_le_log (by norm_num) (show (9 : ℝ) ≤ v - 1 by linarith only [h10])
              linarith only [h9, hle, log_three_gt]
            have hlv2 : 43944 / 10000 < Real.log (v ^ 2 + 1) := by
              have h81 : Real.log (81 : ℝ) = 4 * Real.log 3 := by
                have : (81 : ℝ) = 3 ^ 4 := by norm_num
                rw [this, Real.log_pow]; ring
              have hle := Real.log_le_log (by norm_num) (show (81 : ℝ) ≤ v ^ 2 + 1 by nlinarith only [h10])
              linarith only [h81, hle, log_three_gt]
            have hmul2 := mul_lt_mul_of_pos_left hlv2 h1_sub_rr_pos
            linarith only [hc, hlogs_eq, hlog2_mul, hd2_poly, he2, hlv1, hmul2]

/-- **Regime 3 Master Theorem (`k = 2`, Magic Cutoff):** for all `y > 0`,
    `(1/2) log(1 + r(y)^2) < g_k(2, y, t0Magic y)`. -/
theorem scalar_gap_k2 {y : ℝ} (hy : 0 < y) : rhs_target y < g_k 2 y (t0Magic y) := by
  set v : ℝ := Real.sqrt (1 + 4 * y)
  have hv : 1 < v := by
    dsimp [v]; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hy_eq : yOfV v = y := by
    unfold yOfV; dsimp [v]; rw [Real.sq_sqrt (by linarith)]; ring
  have h := scalar_gap_k2_of_v hv
  rwa [hy_eq] at h

/-- Subharmonic slope-jump admissibility: `0 < t0Opt k y ≤ k (1 + ky) / (ky)` for ALL `k ≥ 2, y > 0`. -/
theorem t0Opt_valid {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    0 < t0Opt k y ∧ t0Opt k y ≤ (k : ℝ) * (1 + (k : ℝ) * y) / ((k : ℝ) * y) := by
  unfold t0Opt
  split_ifs with h2
  · subst h2
    set v : ℝ := Real.sqrt (1 + 4 * y)
    have hv : 1 < v := by dsimp [v]; rw [Real.lt_sqrt (by norm_num)]; linarith
    have hy_eq : yOfV v = y := by unfold yOfV; dsimp [v]; rw [Real.sq_sqrt (by linarith)]; ring
    have ht0 : t0Magic y = 2 / (v - 1) := by rw [← hy_eq]; exact (magic_identities hv).1
    rw [ht0]
    refine ⟨div_pos (by norm_num) (by linarith), ?_⟩
    rw [← hy_eq]; unfold yOfV; push_cast
    have hden : 0 < (2 : ℝ) * ((v ^ 2 - 1) / 4) := by nlinarith
    rw [div_le_div_iff₀ (by linarith) hden]
    nlinarith [sq_nonneg (v - 1)]
  · unfold t0Smooth
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨by positivity, ?_⟩
    have hEq : (k : ℝ) * (1 + (k : ℝ) * y) / ((k : ℝ) * y) = (1 + (k : ℝ) * y) / y := by
      field_simp [hk_pos.ne', hy.ne']
    rw [hEq]

/-- **UNIFIED MASTER SCALAR GAP THEOREM (ALL `k ≥ 2`, ALL `y > 0`):**
    `(1/2) log(1 + r(y)^2) < g_k(k, y, t0Opt k y)` unconditionally over `ℚ`! -/
theorem scalar_gap_all_kge2 {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    rhs_target y < g_k k y (t0Opt k y) := by
  unfold t0Opt
  by_cases h2 : k = 2
  · subst h2; simpa using scalar_gap_k2 hy
  · simp only [h2, ↓reduceIte]
    by_cases h3 : k = 3
    · subst h3; exact scalar_gap_k3 hy
    · exact scalar_gap_kge4 (by omega) hy

end ExtensionD
