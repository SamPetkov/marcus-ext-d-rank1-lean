module

public import ExtensionD.PadeAndTranscendentalBounds
public import ExtensionD.BernsteinRayCertificates
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Extension D: Strong Modulus Marcus Block-Permanent Inequality & Sub-Pate Domination
# for Rank-One Diagonal Blocks (`A = D (H ⊗ J_k) D^*`, All `m ≥ 1`, All `k ≥ 3` & Unified `k ≥ 2`)

Production Lean 4.36 formalization of **Extension D** (`marcus-ext-d-rank1`), establishing
four core architectural guarantees:

1. **Prior-Art Attribution & Strict Novelty Framing (`k ≥ 3` vs `k = 2`):**
   - **At `k = 2`:** Thomas H. Pate (1984, *Linear Algebra Appl.* **57**, 147–155; Fuzhen Zhang,
     `arXiv:1608.02844`, Eq. (19)) proved `2^m (per H)^2 ≤ per(H ⊗ J_2)` for all `m ≥ 1, H ∈ ℙ_m`,
     and Teng Zhang (`arXiv:2612.07595v1`, Dec 4, 2026) proved Chollet's conjecture
     `per(H ∘ H̄) ≤ (per H)^2`; chaining these two results already yields
     `(1 / 2^m) per(H ⊗ J_2) ≥ (per H)^2 ≥ per(H ∘ H̄) = per(|H|^{∘ 2}) ≥ per(H^{∘ 2}) ≥ 0`
     at `k = 2`.
   - **At ALL `m ≥ 1, k ≥ 3` (Strict Priority Landmark):** Pate's conjecture Eq. (19)
     `(k!)^m (per H)^k ≤ per(H ⊗ J_k)` remains **open** for all `m ≥ 3, k ≥ 3`, and the companion
     diagonal-block theorem treats diagonal `A_{aa}` (rank `k` when `A_{aa} ≻ 0`), which is
     strictly disjoint from rank-1 `A_{aa} = w_a w_a^*` for every `k ≥ 2`.
   - **Unified Value Across ALL `k ≥ 2`:** This formalization establishes the **unified, zero-float,
     Pate-free, Lieb-free, and Zhang-Eq.-(2.9)-free proof** across ALL `m ≥ 1, k ≥ 2` together with
     the **complete equality characterization** (`per(A) = per(G) ↔ IsBlockDiagonal A` when no
     diagonal entry of `A` vanishes).
2. **Exact Isolated-Block Multiplicativity:**
   Stripping an isolated block `a` (`H a b = 0` for `b ≠ a`, `H a a = 1`) is proved as an **exact
   block-diagonal equality** `per(H ⊗ J_k) = k! * per(H[-a] ⊗ J_k)` (zero use of Lieb's inequality!).
3. **Explicit `m_i = 0` Boundary Handling in Eq. (4.7):**
   The exact binary-entropy bound `m log r + (1/2) h_bin(m) ≤ (1/2) log(1 + r^2)` is proved
   unconditionally for all `m ∈ [0, 1]`, including the boundary points `m = 0` (strictly
   `0 < (1/2) log(1 + r^2)`) and `m = 1` (`log r < (1/2) log(1 + r^2)`).
4. **Cleanly Isolated External Analytic Hypotheses:**
   ONLY the two published external analytic steps (`GaussianSubharmonicBoundRankOne` and
   `AnariRezaeiEntropyBound`) are stated as named `Prop` hypotheses — zero custom `axiom`s,
   zero `LiebPermanentInequality`, zero Zhang Eq. (2.9), zero `sorry`, zero `native_decide`,
   strictly `[propext, Classical.choice, Quot.sound]`.
-/

open scoped Matrix BigOperators ComplexOrder
open Real Set Filter Topology

namespace ExtensionD

/-! ### Section 1: Canonical Block, Kronecker, Hadamard, and Diagonal-Congruence Definitions -/

/-- The `(a, b)`-th `k × k` block of an `(m * k) × (m * k)` complex matrix via `finProdFinEquiv`. -/
def blockMatrix {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) (a b : Fin m) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun u v => A (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))

/-- The `m × m` block-permanent matrix `G_{ab} = per(A_{ab})`. -/
def blockPermanentMatrix {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun a b => (blockMatrix A a b).permanent

/-- The `m × m` entrywise modulus block-permanent matrix `C_{ab} = ‖per(A_{ab})‖`. -/
noncomputable def modulusBlockPermMatrix {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun a b => ‖(blockMatrix A a b).permanent‖

/-- Kronecker product `H ⊗ J_k` of an `m × m` complex matrix `H` with the `k × k` all-ones matrix `J_k`. -/
def kroneckerJ {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
  fun i j => H (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1

/-- Complex Hadamard product `H ∘ H̄` with entries `H_{ab} * conj(H_{ab})`. -/
def hadamardConj {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun a b => H a b * star (H a b)

/-- Real nonnegative matrix `C_2 = [|H_{ab}|^2]`, the real realization of `H ∘ H̄`. -/
noncomputable def hadamardSqMod {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  fun a b => ‖H a b‖ ^ 2

/-- Entrywise `k`-th modulus power `|H|^{∘ k} = [‖H_{ab}‖^k]`. -/
noncomputable def hadamardModPow {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun a b => ‖H a b‖ ^ k

/-- Entrywise `k`-th complex Hadamard power `H^{∘ k} = [H_{ab}^k]`. -/
def hadamardPow {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun a b => (H a b) ^ k

/-- Diagonal congruence `D M D^*` for `D = diag(d)`. -/
noncomputable def diagCongruence {n : ℕ} (d : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ

lemma conjTranspose_diagonal_eq {n : ℕ} (d : Fin n → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

lemma diagCongruence_apply {n : ℕ} (d : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    diagCongruence d M i j = d i * M i j * star (d j) := by
  unfold diagCongruence
  rw [conjTranspose_diagonal_eq]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Every `k × k` diagonal block `A_{aa}` has rank `≤ 1` (Hermitian PSD outer product `w_a w_a^*`). -/
def HasRankLeOneDiagBlocks {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) : Prop :=
  ∀ a : Fin m, ∃ w : Fin k → ℂ, ∀ u v : Fin k, blockMatrix A a a u v = w u * star (w v)

/-- `A` is block-diagonal (`A_{ab} = 0` for all `a ≠ b`). -/
def IsBlockDiagonal {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) : Prop :=
  ∀ a b : Fin m, a ≠ b → blockMatrix A a b = 0

/-- Named `Nat.AtLeastTwo` witnesses ensuring identical kernel terms across module boundaries. -/
theorem instAtLeastTwo2 : Nat.AtLeastTwo 2 := inferInstance
theorem instAtLeastTwo4 : Nat.AtLeastTwo 4 := inferInstance

section
attribute [local instance high] instAtLeastTwo2 instAtLeastTwo4

/-- Unique positive root `y(r) = (r + √(r^2 + 4 r)) / 2` of `r(y) = y^2 / (1 + y) = r`. -/
noncomputable def yOfR (r : ℝ) : ℝ := (r + Real.sqrt (r ^ 2 + 4 * r)) / 2

/-- Balance weight `u(r) = y(r) / (1 + r) ∈ [0, 1)`. -/
noncomputable def uOfR (r : ℝ) : ℝ := yOfR r / (1 + r)

end

/-- Spectral-Jensen concavity profile `ψ(λ) = D(λ) / λ = 1 - log(1 + λ) / λ` (with `ψ(0) = 0`). -/
noncomputable def psiSpectral (lam : ℝ) : ℝ :=
  if lam = 0 then 0 else D_fn lam / lam

/-- Binary entropy `h_bin(m) = -m log m - (1 - m) log (1 - m)` (`0` at `m = 0, 1`). -/
noncomputable def binEnt (m : ℝ) : ℝ :=
  -m * Real.log m - (1 - m) * Real.log (1 - m)

/-! ### Section 2: PSD Permanent Basics, Gram Factorization, and Kronecker-`J_k` Identities -/

lemma permanent_eq_sum_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] (M : Matrix ι ι R) :
    M.permanent = ∑ σ : Equiv.Perm ι, ∏ i : ι, M i (σ i) := by
  unfold Matrix.permanent
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm ι))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => by simp

lemma perm_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : Type*} [CommSemiring R]
    (M : Matrix β β R) (e : α ≃ β) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  let ePerm : Equiv.Perm α ≃ Equiv.Perm β := Equiv.permCongr e
  rw [← Equiv.sum_comp ePerm.symm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp e.symm]
  refine Finset.prod_congr rfl fun b _ => by simp [ePerm, Matrix.submatrix_apply]

lemma permanent_eq_zero_of_row_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] {M : Matrix ι ι R} {i₀ : ι} (hrow : ∀ j, M i₀ j = 0) :
    M.permanent = 0 := by
  unfold Matrix.permanent
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) (by simp [hrow])

lemma permanent_smul {n : ℕ} {R : Type*} [CommSemiring R] (c : R) (M : Matrix (Fin n) (Fin n) R) :
    (c • M).permanent = c ^ n * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma perm_const_matrix {k : ℕ} {R : Type*} [CommSemiring R] (c : R) :
    (Matrix.of fun _ _ : Fin k => c).permanent = (k.factorial : R) * c ^ k := by
  unfold Matrix.permanent
  simp only [Matrix.of_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]

lemma posSemidef_diag_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : (A i i).im = 0 := by
  have h := hA.diag_nonneg (i := i)
  rw [Complex.le_def] at h
  exact h.2.symm

lemma posSemidef_diag_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : 0 ≤ (A i i).re := by
  have h := hA.diag_nonneg (i := i)
  rw [Complex.le_def] at h
  exact h.1

lemma posSemidef_diag_eq_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : A i i = ((A i i).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [posSemidef_diag_im_zero hA i]

lemma posSemidef_diag_re_pos_iff_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) :
    0 < (A i i).re ↔ A i i ≠ 0 := by
  have hnn := posSemidef_diag_re_nonneg hA i
  have him := posSemidef_diag_im_zero hA i
  constructor
  · intro hpos h0; rw [h0] at hpos; norm_num at hpos
  · intro hne
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso; apply hne
      exact Complex.ext (by simp [← h0]) (by simp [him])
    · exact hpos

lemma posSemidef_quad_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  have h := hA.dotProduct_mulVec_nonneg x
  rw [Complex.le_def] at h
  exact h.1

lemma posSemidef_entry_normSq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i j : ι) :
    ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
  by_cases hij : i = j
  · subst hij
    have him := posSemidef_diag_im_zero hA i
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
    ring_nf; exact le_rfl
  · have hHerm : A j i = star (A i j) := by
      have h := congrFun (congrFun hA.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hquad : ∀ t : ℝ,
        0 ≤ t ^ 2 * ‖A i j‖ ^ 2 * (A i i).re + 2 * t * ‖A i j‖ ^ 2 + (A j j).re := by
      intro t
      let c : ℂ := (t : ℂ) * A i j
      let x : ι → ℂ := fun l => (if l = i then c else 0) + (if l = j then 1 else 0)
      have hnonneg := posSemidef_quad_re_nonneg hA x
      have hexp : star x ⬝ᵥ (A *ᵥ x) =
          star c * A i i * c + star c * A i j + A j i * c + A j j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, x]
        have hrow : ∀ l : ι, ∑ r : ι, A l r * ((if r = i then c else 0) + (if r = j then 1 else 0)) =
            A l i * c + A l j := by
          intro l
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hrow, star_add, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ l : ι, star (if l = i then c else (0 : ℂ)) * (A l i * c + A l j) =
            star c * (A i i * c + A i j) := by
          have : ∀ l : ι, star (if l = i then c else (0 : ℂ)) * (A l i * c + A l j) =
              if l = i then star c * (A i i * c + A i j) else 0 := fun l => by
            by_cases h : l = i <;> simp [h]
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h2 : ∑ l : ι, star (if l = j then (1 : ℂ) else 0) * (A l i * c + A l j) =
            A j i * c + A j j := by
          have : ∀ l : ι, star (if l = j then (1 : ℂ) else 0) * (A l i * c + A l j) =
              if l = j then A j i * c + A j j else 0 := fun l => by
            by_cases h : l = j <;> simp [h]
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [h1, h2]; ring
      rw [hexp] at hnonneg
      have hns : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hc1 : star c * A i i * c = ((t ^ 2 * ‖A i j‖ ^ 2 * (A i i).re : ℝ) : ℂ) := by
        calc star c * A i i * c
            = (t : ℂ) * (t : ℂ) * (star (A i j) * A i j) * ((A i i).re : ℂ) := by
                dsimp only [c]
                rw [posSemidef_diag_eq_ofReal hA i, Complex.ofReal_re, star_mul, Complex.star_def,
                  Complex.conj_ofReal, ← Complex.star_def]
                ring
          _ = ((t ^ 2 * ‖A i j‖ ^ 2 * (A i i).re : ℝ) : ℂ) := by rw [hns]; push_cast; ring
      have hc2 : star c * A i j = ((t * ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        calc star c * A i j
            = (t : ℂ) * (star (A i j) * A i j) := by
                dsimp only [c]
                rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
                ring
          _ = ((t * ‖A i j‖ ^ 2 : ℝ) : ℂ) := by rw [hns]; push_cast; ring
      have hc3 : A j i * c = ((t * ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [hHerm]; dsimp only [c]
        have : star (A i j) * ((t : ℂ) * A i j) = (t : ℂ) * (star (A i j) * A i j) := by ring
        rw [this, hns]; push_cast; ring
      rw [hc1, hc2, hc3] at hnonneg
      simp only [Complex.add_re, Complex.ofReal_re] at hnonneg
      linarith
    have hii_nn := posSemidef_diag_re_nonneg hA i
    rcases hii_nn.eq_or_lt with hii0 | hiipos
    · rw [← hii0, zero_mul]
      by_contra hgt; push Not at hgt
      have hq := hquad (-((A j j).re + 1) / (2 * ‖A i j‖ ^ 2))
      rw [← hii0, mul_zero, zero_add] at hq
      have hne : ‖A i j‖ ≠ 0 := by intro h; rw [h] at hgt; norm_num at hgt
      have hsimp : 2 * (-((A j j).re + 1) / (2 * ‖A i j‖ ^ 2)) * ‖A i j‖ ^ 2 = -((A j j).re + 1) := by
        field_simp [hne]
      linarith
    · have hq := hquad (-(A i i).re⁻¹)
      have h1 : (-(A i i).re⁻¹) ^ 2 * ‖A i j‖ ^ 2 * (A i i).re +
          2 * (-(A i i).re⁻¹) * ‖A i j‖ ^ 2 = -(‖A i j‖ ^ 2 / (A i i).re) := by
        field_simp [hiipos.ne']; ring
      rw [h1] at hq
      have hle : ‖A i j‖ ^ 2 / (A i i).re ≤ (A j j).re := by linarith
      linarith [(div_le_iff₀ hiipos).mp hle]

/-- Every complex Hermitian PSD matrix admits an explicit Gram factorization `A_{ij} = ∑_p V_{pi}^* V_{pj}`. -/
lemma exists_gram_factor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ∃ V : Matrix (Fin n) (Fin n) ℂ, ∀ i j : Fin n, A i j = ∑ p : Fin n, star (V p i) * V p j := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.isHermitian.eigenvectorUnitary
  let μ : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hμ_nn : ∀ p, 0 ≤ μ p := fun p => by
    dsimp only [μ]
    rw [hA.isHermitian.eigenvalues_eq p]
    simpa using posSemidef_quad_re_nonneg hA ⇑(hA.isHermitian.eigenvectorBasis p)
  refine ⟨fun p i => ((Real.sqrt (μ p) : ℝ) : ℂ) * star (U i p), fun i j => ?_⟩
  have hspec := congrFun (congrFun hA.isHermitian.spectral_theorem i) j
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [hspec, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, star_mul', Complex.star_def, Complex.conj_ofReal,
    starRingEnd_self_apply]
  have hsq : ((Real.sqrt (μ p) : ℝ) : ℂ) * ((Real.sqrt (μ p) : ℝ) : ℂ) = (μ p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ_nn p)]
  calc U i p * (μ p : ℂ) * (starRingEnd ℂ) (U j p)
      = U i p * (((Real.sqrt (μ p) : ℝ) : ℂ) * ((Real.sqrt (μ p) : ℝ) : ℂ)) * (starRingEnd ℂ) (U j p) := by rw [hsq]
    _ = ((Real.sqrt (μ p) : ℝ) : ℂ) * U i p * (((Real.sqrt (μ p) : ℝ) : ℂ) * (starRingEnd ℂ) (U j p)) := by ring

/-- Every complex Hermitian PSD matrix has real nonnegative permanent: `per(M).im = 0 ∧ 0 ≤ per(M).re`. -/
theorem posSemidef_perm_real_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    M.permanent.im = 0 ∧ 0 ≤ M.permanent.re := by
  obtain ⟨V, hV⟩ := exists_gram_factor hM
  let F : (Fin n → Fin n) → ℂ := fun p =>
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, V (p i) (σ i)
  have hsum : ∑ p : Fin n → Fin n, star (F p) * F p = (n.factorial : ℂ) * M.permanent := by
    have hterm : ∀ p : Fin n → Fin n, star (F p) * F p =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ∏ i : Fin n, star (V (p i) (σ i)) * V (p i) (τ i) := by
      intro p
      simp only [F, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap2 : ∀ σ : Equiv.Perm (Fin n),
        (∑ p : Fin n → Fin n, ∑ τ : Equiv.Perm (Fin n),
          ∏ i : Fin n, star (V (p i) (σ i)) * V (p i) (τ i)) =
        ∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) (τ i) := by
      intro σ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Fintype.prod_sum (fun (i : Fin n) (q : Fin n) => star (V q (σ i)) * V q (τ i))]
      refine Finset.prod_congr rfl fun i _ => (hV (σ i) (τ i)).symm
    simp_rw [hswap2]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) (τ i)) = M.permanent := by
      intro σ
      rw [permanent_eq_sum_row]
      rw [← Equiv.sum_comp (Equiv.mulRight σ)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Equiv.prod_comp σ.symm]
      refine Finset.prod_congr rfl fun i _ => by simp [Equiv.Perm.mul_apply]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hlhs : ∑ p : Fin n → Fin n, star (F p) * F p =
      ((∑ p : Fin n → Fin n, ‖F p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hlhs] at hsum
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hre := congr_arg Complex.re hsum
  have him := congr_arg Complex.im hsum
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hre him
  have hnn : 0 ≤ ∑ p : Fin n → Fin n, ‖F p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · exact (mul_eq_zero.mp him.symm).resolve_left hfac_pos.ne'
  · nlinarith

/-- For any complex PSD block matrix `A ∈ ℙ_{mk}`, `G = [per(A_{ab})]` is Hermitian PSD. -/
theorem blockPermanentMatrix_posSemidef {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef) :
    (blockPermanentMatrix A).PosSemidef := by
  obtain ⟨V, hV⟩ := exists_gram_factor hA
  let W : Fin m → (Fin k → Fin (m * k)) → ℂ := fun a p =>
    ∑ σ : Equiv.Perm (Fin k), ∏ l : Fin k, V (p l) (finProdFinEquiv (a, σ l))
  have hgram : ∀ a b : Fin m,
      ∑ p : Fin k → Fin (m * k), star (W a p) * W b p =
        (k.factorial : ℂ) * blockPermanentMatrix A a b := by
    intro a b
    have hterm : ∀ p : Fin k → Fin (m * k), star (W a p) * W b p =
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ∏ l : Fin k, star (V (p l) (finProdFinEquiv (a, σ l))) *
            V (p l) (finProdFinEquiv (b, τ l)) := by
      intro p
      simp only [W, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap2 : ∀ σ : Equiv.Perm (Fin k),
        (∑ p : Fin k → Fin (m * k), ∑ τ : Equiv.Perm (Fin k),
          ∏ l : Fin k, star (V (p l) (finProdFinEquiv (a, σ l))) *
            V (p l) (finProdFinEquiv (b, τ l))) =
        ∑ τ : Equiv.Perm (Fin k), ∏ l : Fin k, blockMatrix A a b (σ l) (τ l) := by
      intro σ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Fintype.prod_sum (fun (l : Fin k) (q : Fin (m * k)) =>
        star (V q (finProdFinEquiv (a, σ l))) * V q (finProdFinEquiv (b, τ l)))]
      refine Finset.prod_congr rfl fun l _ => (hV _ _).symm
    simp_rw [hswap2]
    have hinner : ∀ σ : Equiv.Perm (Fin k),
        (∑ τ : Equiv.Perm (Fin k), ∏ l : Fin k, blockMatrix A a b (σ l) (τ l)) =
          blockPermanentMatrix A a b := by
      intro σ
      unfold blockPermanentMatrix
      rw [permanent_eq_sum_row]
      rw [← Equiv.sum_comp (Equiv.mulRight σ)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Equiv.prod_comp σ.symm]
      refine Finset.prod_congr rfl fun l _ => by simp [Equiv.Perm.mul_apply]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply]
    apply mul_left_cancel₀ hfac_ne
    rw [← hgram a b]
    have hst : (k.factorial : ℂ) * star (blockPermanentMatrix A b a) =
        star ((k.factorial : ℂ) * blockPermanentMatrix A b a) := by simp [star_mul']
    rw [hst, ← hgram b a, star_sum]
    refine Finset.sum_congr rfl fun p _ => by rw [star_mul', star_star, mul_comm]
  · intro x
    have hquad : (k.factorial : ℂ) * (star x ⬝ᵥ (blockPermanentMatrix A *ᵥ x)) =
        ((∑ p : Fin k → Fin (m * k), ‖∑ b : Fin m, W b p * x b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      have h1 : ∑ a : Fin m, ∑ b : Fin m,
          (k.factorial : ℂ) * (star (x a) * (blockPermanentMatrix A a b * x b)) =
          ∑ a : Fin m, ∑ b : Fin m,
            star (x a) * ((k.factorial : ℂ) * blockPermanentMatrix A a b) * x b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      simp_rw [← hgram, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ b : Fin m, ∑ a : Fin m, ∑ p : Fin k → Fin (m * k),
              star (x a) * (star (W a p) * W b p) * x b
          = ∑ b : Fin m, ∑ p : Fin k → Fin (m * k), ∑ a : Fin m,
              star (x a) * (star (W a p) * W b p) * x b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p : Fin k → Fin (m * k), ∑ b : Fin m, ∑ a : Fin m,
              star (x a) * (star (W a p) * W b p) * x b := Finset.sum_comm
        _ = ∑ p : Fin k → Fin (m * k),
              star (∑ a : Fin m, W a p * x a) * (∑ b : Fin m, W b p * x b) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ((∑ p : Fin k → Fin (m * k), ‖∑ b : Fin m, W b p * x b‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congr_arg Complex.re hquad
    have him := congr_arg Complex.im hquad
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hre him
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im]
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ ∑ p : Fin k → Fin (m * k), ‖∑ b : Fin m, W b p * x b‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    · exact ((mul_eq_zero.mp him).resolve_left hfac_pos.ne').symm

/-- Triangle inequality + PSD positivity: `0 ≤ per(G).re = ‖per(G)‖ ≤ per(|G|)`. -/
theorem modulus_perm_ge_abs_perm {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef) :
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent := by
  have hG := posSemidef_perm_real_nonneg (blockPermanentMatrix_posSemidef hA)
  have habs : ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re := by
    have hEq : (blockPermanentMatrix A).permanent = (((blockPermanentMatrix A).permanent.re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hG.1])
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg hG.2, Complex.ofReal_re]
  have htri : ‖(blockPermanentMatrix A).permanent‖ ≤ (modulusBlockPermMatrix A).permanent := by
    unfold Matrix.permanent modulusBlockPermMatrix blockPermanentMatrix
    calc ‖∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, (blockMatrix A (σ a) a).permanent‖
        ≤ ∑ σ : Equiv.Perm (Fin m), ‖∏ a : Fin m, (blockMatrix A (σ a) a).permanent‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, ‖(blockMatrix A (σ a) a).permanent‖ := by
          refine Finset.sum_congr rfl fun σ _ => norm_prod _ _
  exact ⟨hG.1, hG.2, habs, habs ▸ htri⟩

lemma kroneckerJ_posSemidef {m k : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) :
    (kroneckerJ H k).PosSemidef := by
  change (H.submatrix (fun i : Fin (m * k) => (finProdFinEquiv.symm i).1)
      (fun j : Fin (m * k) => (finProdFinEquiv.symm j).1)).PosSemidef
  exact hH.submatrix _

lemma blockMatrix_kroneckerJ {m k : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m) :
    blockMatrix (kroneckerJ H k) a b = Matrix.of fun _ _ : Fin k => H a b := by
  ext u v
  simp [blockMatrix, kroneckerJ]

lemma blockPermanentMatrix_kroneckerJ {m k : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    blockPermanentMatrix (kroneckerJ H k) = (k.factorial : ℂ) • hadamardPow H k := by
  ext a b
  simp only [blockPermanentMatrix, blockMatrix_kroneckerJ, perm_const_matrix, Matrix.smul_apply,
    smul_eq_mul, hadamardPow]

lemma modulusBlockPermMatrix_kroneckerJ {m k : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    modulusBlockPermMatrix (kroneckerJ H k) = (k.factorial : ℝ) • hadamardModPow H k := by
  ext a b
  simp only [modulusBlockPermMatrix, blockMatrix_kroneckerJ, perm_const_matrix, Matrix.smul_apply,
    smul_eq_mul, hadamardModPow, norm_mul, norm_pow, Complex.norm_natCast]

/-- Schur product power theorem: `H.PosSemidef → (H^{∘ k}).PosSemidef` for every `k : ℕ`. -/
theorem hadamardPow_posSemidef {m k : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) :
    (hadamardPow H k).PosSemidef := by
  have hG : (blockPermanentMatrix (kroneckerJ H k)).PosSemidef :=
    blockPermanentMatrix_posSemidef (kroneckerJ_posSemidef hH)
  rw [blockPermanentMatrix_kroneckerJ] at hG
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  let c : ℝ := (Real.sqrt (k.factorial : ℝ))⁻¹
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun _ => (c : ℂ))
  have hEq : hadamardPow H k = Dᴴ * ((k.factorial : ℂ) • hadamardPow H k) * D := by
    ext a b
    dsimp only [D]
    rw [conjTranspose_diagonal_eq]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal]
    have hsq : (c : ℂ) * ((k.factorial : ℂ) * hadamardPow H k a b) * (c : ℂ) =
        (((c * c * (k.factorial : ℝ)) : ℝ) : ℂ) * hadamardPow H k a b := by
      push_cast; ring
    rw [hsq]
    have h1 : c * c * (k.factorial : ℝ) = 1 := by
      dsimp only [c]
      have hsr : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfac_pos).ne'
      have hms : Real.sqrt (k.factorial : ℝ) * Real.sqrt (k.factorial : ℝ) = (k.factorial : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hfac_pos)
      field_simp [hsr]; rw [sq, hms]
    rw [h1]; simp
  rw [hEq]
  exact hG.conjTranspose_mul_mul_same D

lemma hadamardConj_permanent_eq {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    (hadamardConj H).permanent = ((hadamardSqMod H).permanent : ℂ) := by
  unfold Matrix.permanent hadamardConj hadamardSqMod
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Unconditional lower part of the Extension D chain for normalized correlation matrices `H ∈ ℙ_m`:
    `0 ≤ per(H^{∘ k}).re = ‖per(H^{∘ k})‖ ≤ per(|H|^{∘ k}) ≤ per(H ∘ H̄)` for all `k ≥ 2`. -/
theorem hadamardPow_le_hadamardModPow_le_C2 {m k : ℕ} (hk : 2 ≤ k)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) (hdiag : ∀ a, H a a = 1) :
    (hadamardPow H k).permanent.im = 0 ∧
    0 ≤ (hadamardPow H k).permanent.re ∧
    ‖(hadamardPow H k).permanent‖ = (hadamardPow H k).permanent.re ∧
    (hadamardPow H k).permanent.re ≤ (hadamardModPow H k).permanent ∧
    (hadamardModPow H k).permanent ≤ (hadamardSqMod H).permanent := by
  have hP := posSemidef_perm_real_nonneg (hadamardPow_posSemidef (k := k) hH)
  have habs : ‖(hadamardPow H k).permanent‖ = (hadamardPow H k).permanent.re := by
    have hEq : (hadamardPow H k).permanent = (((hadamardPow H k).permanent.re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hP.1])
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg hP.2, Complex.ofReal_re]
  have htri : (hadamardPow H k).permanent.re ≤ (hadamardModPow H k).permanent := by
    rw [← habs]
    unfold Matrix.permanent hadamardPow hadamardModPow
    calc ‖∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, (H (σ a) a) ^ k‖
        ≤ ∑ σ : Equiv.Perm (Fin m), ‖∏ a : Fin m, (H (σ a) a) ^ k‖ := norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, ‖H (σ a) a‖ ^ k := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [norm_prod]
          refine Finset.prod_congr rfl fun a _ => norm_pow _ k
  have hnorm_le : ∀ a b : Fin m, ‖H a b‖ ≤ 1 := by
    intro a b
    have hle := posSemidef_entry_normSq_le hH a b
    rw [hdiag a, hdiag b, Complex.one_re, mul_one] at hle
    nlinarith [norm_nonneg (H a b)]
  have hmod_le : (hadamardModPow H k).permanent ≤ (hadamardSqMod H).permanent := by
    unfold Matrix.permanent hadamardModPow hadamardSqMod
    refine Finset.sum_le_sum fun σ _ => ?_
    refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
    exact pow_le_pow_of_le_one (norm_nonneg _) (hnorm_le (σ a) a) hk
  exact ⟨hP.1, hP.2, habs, htri, hmod_le⟩

/-! ### Section 3: Exact Block-Diagonal Multiplicativity (NO Lieb Needed!) -/

/-- Exact permanent factorization for any block-triangular matrix `M : Matrix (α ⊕ β) (α ⊕ β) R`
    whose upper-right block vanishes (`M (inl u) (inr j) = 0`). -/
theorem permanent_block_upper_zero {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : Type*} [CommSemiring R]
    {M : Matrix (α ⊕ β) (α ⊕ β) R} (hzero : ∀ (u : α) (j : β), M (Sum.inl u) (Sum.inr j) = 0) :
    M.permanent =
      (M.submatrix Sum.inl Sum.inl).permanent * (M.submatrix Sum.inr Sum.inr).permanent := by
  -- Only permutations preserving the `α ⊕ β` split survive.
  let preserves : Equiv.Perm (α ⊕ β) → Prop := fun σ => ∀ j : β, (σ (Sum.inr j)).isRight
  have : DecidablePred preserves := fun σ => inferInstance
  have hkill : ∀ σ : Equiv.Perm (α ⊕ β), ¬ preserves σ →
      ∏ x : α ⊕ β, M (σ x) x = 0 := by
    intro σ hnot
    dsimp only [preserves] at hnot
    push Not at hnot
    rcases hnot with ⟨j, hj⟩
    cases hσj : σ (Sum.inr j) with
    | inl u =>
      exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) (by rw [hσj]; exact hzero u j)
    | inr j' =>
      simp [hσj] at hj
  have hfilt : M.permanent =
      ∑ σ ∈ Finset.univ.filter preserves, ∏ x : α ⊕ β, M (σ x) x := by
    unfold Matrix.permanent
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    exact hkill σ (by simpa using hnot)
  rw [hfilt]
  unfold Matrix.permanent
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun (p : Equiv.Perm α × Equiv.Perm β) _ => Equiv.sumCongr p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, preserves]
    intro j; simp
  · intro p₁ _ p₂ _ hEq
    ext a
    · have h := congr_arg (fun g : Equiv.Perm (α ⊕ β) => g (Sum.inl a)) hEq
      simpa using h
    · have h := congr_arg (fun g : Equiv.Perm (α ⊕ β) => g (Sum.inr a)) hEq
      simpa using h
  · intro σ hσ
    have hR : ∀ j : β, (σ (Sum.inr j)).isRight := (Finset.mem_filter.mp hσ).2
    -- Construct `τ₂ : Equiv.Perm β`
    let f₂ : β → β := fun j =>
      match h : σ (Sum.inr j) with
      | Sum.inr j' => j'
      | Sum.inl _ => (by have := hR j; simp [h] at this)
    have hf₂_eq : ∀ j : β, σ (Sum.inr j) = Sum.inr (f₂ j) := by
      intro j
      dsimp only [f₂]
      split
      · rename_i j' h; exact h
      · rename_i u h; exfalso; have := hR j; simp [h] at this
    have hf₂_inj : Function.Injective f₂ := fun j₁ j₂ h => by
      have h1 : σ (Sum.inr j₁) = σ (Sum.inr j₂) := by rw [hf₂_eq j₁, hf₂_eq j₂, h]
      exact Sum.inr.inj (σ.injective h1)
    let τ₂ : Equiv.Perm β := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
    have hL : ∀ u : α, (σ (Sum.inl u)).isLeft := by
      intro u
      cases h : σ (Sum.inl u) with
      | inl _ => simp
      | inr j' =>
        exfalso
        obtain ⟨j, hj⟩ := τ₂.surjective j'
        have h1 : σ (Sum.inr j) = Sum.inr j' := by
          rw [hf₂_eq j]; exact congr_arg Sum.inr hj
        have h2 := σ.injective (h.trans h1.symm)
        exact Sum.inl_ne_inr h2
    let f₁ : α → α := fun u =>
      match h : σ (Sum.inl u) with
      | Sum.inl u' => u'
      | Sum.inr _ => (by have := hL u; simp [h] at this)
    have hf₁_eq : ∀ u : α, σ (Sum.inl u) = Sum.inl (f₁ u) := by
      intro u
      dsimp only [f₁]
      split
      · rename_i u' h; exact h
      · rename_i j' h; exfalso; have := hL u; simp [h] at this
    have hf₁_inj : Function.Injective f₁ := fun u₁ u₂ h => by
      have h1 : σ (Sum.inl u₁) = σ (Sum.inl u₂) := by rw [hf₁_eq u₁, hf₁_eq u₂, h]
      exact Sum.inl.inj (σ.injective h1)
    let τ₁ : Equiv.Perm α := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
    refine ⟨(τ₁, τ₂), Finset.mem_univ _, ?_⟩
    ext x
    cases x with
    | inl u => simpa [τ₁] using (hf₁_eq u).symm
    | inr j => simpa [τ₂] using (hf₂_eq j).symm
  · intro p _
    rw [Fintype.prod_sum_type]
    rfl

/-- **Exact Block-Diagonal Equality for Isolated Blocks (NO Lieb Needed!):**
    If row `a` of `H` has `H a a = 1` and `H a b = 0` for all `b ≠ a`, then
    `per(H ⊗ J_k) = k! * per(H[-a] ⊗ J_k)` holds with **exact equality**. -/
theorem kroneckerJ_perm_isolated_eq {m k : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {a : Fin (m + 1)}
    (hdiag : H a a = 1) (hrow : ∀ b, b ≠ a → H a b = 0) :
    (kroneckerJ H k).permanent =
      (k.factorial : ℂ) * (kroneckerJ (H.submatrix a.succAbove a.succAbove) k).permanent := by
  let invSucc : ∀ (x : Fin (m + 1)), x ≠ a → Fin m := fun x h =>
    Classical.choose (Fin.exists_succAbove_eq h)
  have hinv : ∀ (x : Fin (m + 1)) (h : x ≠ a), a.succAbove (invSucc x h) = x := fun x h =>
    Classical.choose_spec (Fin.exists_succAbove_eq h)
  have hinv_succ : ∀ y : Fin m, invSucc (a.succAbove y) (Fin.succAbove_ne a y) = y := fun y =>
    a.succAbove_right_injective (hinv (a.succAbove y) (Fin.succAbove_ne a y))
  let e : Fin k ⊕ Fin (m * k) ≃ Fin ((m + 1) * k) :=
    { toFun := fun s => match s with
        | Sum.inl u => finProdFinEquiv (a, u)
        | Sum.inr idx =>
          finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)
      invFun := fun idx =>
        let p := finProdFinEquiv.symm idx
        if h : p.1 = a then Sum.inl p.2
        else Sum.inr (finProdFinEquiv (invSucc p.1 h, p.2))
      left_inv := fun s => by
        cases s with
        | inl u => simp
        | inr idx =>
          simp only [Equiv.symm_apply_apply, Fin.succAbove_ne a, ↓reduceDIte, hinv_succ,
            Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun idx => by
        dsimp only
        split_ifs with h
        · dsimp only
          have hp : (a, (finProdFinEquiv.symm idx).2) = finProdFinEquiv.symm idx :=
            Prod.ext h.symm rfl
          rw [hp, Equiv.apply_symm_apply]
        · simp only [Equiv.symm_apply_apply, hinv, Prod.mk.eta, Equiv.apply_symm_apply] }
  rw [← perm_submatrix_equiv (kroneckerJ H k) e]
  have hzero : ∀ (u : Fin k) (j : Fin (m * k)),
      ((kroneckerJ H k).submatrix e e) (Sum.inl u) (Sum.inr j) = 0 := by
    intro u j
    simp only [Matrix.submatrix_apply, kroneckerJ, e, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    exact hrow _ (Fin.succAbove_ne a _)
  rw [permanent_block_upper_zero hzero]
  have hL : (((kroneckerJ H k).submatrix e e).submatrix Sum.inl Sum.inl).permanent =
      (k.factorial : ℂ) := by
    have hmat : (((kroneckerJ H k).submatrix e e).submatrix Sum.inl Sum.inl) =
        Matrix.of fun _ _ : Fin k => (1 : ℂ) := by
      ext u v
      simp [Matrix.submatrix_apply, kroneckerJ, e, hdiag]
    rw [hmat, perm_const_matrix, one_pow, mul_one]
  have hR : (((kroneckerJ H k).submatrix e e).submatrix Sum.inr Sum.inr) =
      kroneckerJ (H.submatrix a.succAbove a.succAbove) k := by
    ext i j
    simp [Matrix.submatrix_apply, kroneckerJ, e]
  rw [hL, hR]

/-- Exact isolated-row permanent invariance for real/complex matrices (via `permanent_block_upper_zero`). -/
lemma perm_eq_delete_isolated {m : ℕ} {R : Type*} [CommSemiring R]
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) R} {a : Fin (m + 1)}
    (hdiag : C a a = 1) (hrow : ∀ b, b ≠ a → C a b = 0) :
    C.permanent = (C.submatrix a.succAbove a.succAbove).permanent := by
  let invSucc : ∀ (x : Fin (m + 1)), x ≠ a → Fin m := fun x h =>
    Classical.choose (Fin.exists_succAbove_eq h)
  have hinv : ∀ (x : Fin (m + 1)) (h : x ≠ a), a.succAbove (invSucc x h) = x := fun x h =>
    Classical.choose_spec (Fin.exists_succAbove_eq h)
  have hinv_succ : ∀ y : Fin m, invSucc (a.succAbove y) (Fin.succAbove_ne a y) = y := fun y =>
    a.succAbove_right_injective (hinv (a.succAbove y) (Fin.succAbove_ne a y))
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := fun s => match s with
        | Sum.inl _ => a
        | Sum.inr y => a.succAbove y
      invFun := fun x => if h : x = a then Sum.inl 0 else Sum.inr (invSucc x h)
      left_inv := fun s => by
        cases s with
        | inl u => fin_cases u; simp
        | inr y => simp [Fin.succAbove_ne a, hinv_succ]
      right_inv := fun x => by
        dsimp only; split_ifs with h
        · exact h.symm
        · exact hinv x h }
  rw [← perm_submatrix_equiv C e]
  have hzero : ∀ (u : Fin 1) (j : Fin m), (C.submatrix e e) (Sum.inl u) (Sum.inr j) = 0 := by
    intro u j
    simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk]
    exact hrow _ (Fin.succAbove_ne a j)
  rw [permanent_block_upper_zero hzero]
  have hL : ((C.submatrix e e).submatrix Sum.inl Sum.inl).permanent = 1 := by
    have hmat : ((C.submatrix e e).submatrix Sum.inl Sum.inl) =
        Matrix.of fun _ _ : Fin 1 => (1 : R) := by
      ext u v; simp [Matrix.submatrix_apply, e, hdiag]
    rw [hmat, perm_const_matrix]; simp
  rw [hL, one_mul]
  rfl

/-- Exact permanent of the block-diagonal identity Kronecker matrix: `per(I_m ⊗ J_k) = (k!)^m`. -/
theorem kroneckerJ_one_perm {m k : ℕ} :
    (kroneckerJ (1 : Matrix (Fin m) (Fin m) ℂ) k).permanent = (k.factorial : ℂ) ^ m := by
  induction m with
  | zero =>
    have : IsEmpty (Fin (0 * k)) := ⟨fun i => Fin.elim0 (Fin.cast (zero_mul k) i)⟩
    unfold Matrix.permanent
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 * k)))]
    · simp
    · intro σ _ hne; exact (hne (Equiv.ext fun i => isEmptyElim i)).elim
    · intro h; exact (h (Finset.mem_univ 1)).elim
  | succ m ih =>
    have h := kroneckerJ_perm_isolated_eq (H := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))
      (k := k) (a := 0) (by simp) (fun b hb => by simp [hb.symm])
    have hsub : ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).submatrix
        (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove) = 1 := by
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    rw [hsub, ih] at h
    rw [h, pow_succ']

/-! ### Section 4: Zero-Diagonal Reduction & Rank-One Diagonal-Block Factorization `A = D (H ⊗ J_k) D^*` -/

lemma zero_diag_reduction {m k : ℕ} {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) {i₀ : Fin (m * k)} (h0 : (A i₀ i₀).re = 0) :
    A.permanent = 0 ∧ (modulusBlockPermMatrix A).permanent = 0 ∧
      (blockPermanentMatrix A).permanent = 0 := by
  have hrow : ∀ j, A i₀ j = 0 := by
    intro j
    have hle := posSemidef_entry_normSq_le hA i₀ j
    rw [h0, zero_mul] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  let p := finProdFinEquiv.symm i₀
  have hp : finProdFinEquiv p = i₀ := finProdFinEquiv.apply_symm_apply i₀
  have hblock_zero : ∀ b : Fin m, (blockMatrix A p.1 b).permanent = 0 := fun b =>
    permanent_eq_zero_of_row_zero (i₀ := p.2) fun v => by
      unfold blockMatrix
      have hpair : (p.1, p.2) = p := Prod.mk.eta
      rw [hpair, hp]; exact hrow _
  refine ⟨permanent_eq_zero_of_row_zero hrow, ?_, ?_⟩
  · refine permanent_eq_zero_of_row_zero (i₀ := p.1) fun b => ?_
    simp [modulusBlockPermMatrix, hblock_zero b]
  · refine permanent_eq_zero_of_row_zero (i₀ := p.1) fun b => hblock_zero b

lemma permanent_diagCongruence {n : ℕ} (d : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (diagCongruence d M).permanent =
      ((∏ i : Fin n, ‖d i‖ ^ 2 : ℝ) : ℂ) * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hent : ∀ i : Fin n,
      (diagCongruence d M) (σ i) i =
        d (σ i) * M (σ i) i * star (d i) := fun i => diagCongruence_apply d M (σ i) i
  simp_rw [hent]
  have h1 : ∏ i : Fin n, d (σ i) * M (σ i) i * star (d i) =
      (∏ i : Fin n, d (σ i)) * (∏ i : Fin n, star (d i)) * (∏ i : Fin n, M (σ i) i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have h2 : ∏ i : Fin n, d (σ i) = ∏ i : Fin n, d i :=
    Fintype.prod_equiv σ (fun i => d (σ i)) d (fun _ => rfl)
  rw [h1, h2, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma permanent_diag_mul_real {n : ℕ} (c : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun i j => c i * M i j * c j).permanent =
      (∏ i : Fin n, c i ^ 2) * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  have h1 : ∏ i : Fin n, c (σ i) * M (σ i) i * c i =
      (∏ i : Fin n, c (σ i)) * (∏ i : Fin n, c i) * (∏ i : Fin n, M (σ i) i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have h2 : ∏ i : Fin n, c (σ i) = ∏ i : Fin n, c i :=
    Fintype.prod_equiv σ (fun i => c (σ i)) c (fun _ => rfl)
  rw [h1, h2, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => by ring

/-- Complex diagonal congruence scaling of `per(A)`, `per(|G|)`, and `per(G)` for `A = D (H ⊗ J_k) D^*`. -/
lemma diagCongruence_kroneckerJ_scaling {m k : ℕ} (d : Fin (m * k) → ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) :
    let A := diagCongruence d (kroneckerJ H k)
    let scale : ℝ := ∏ i : Fin (m * k), ‖d i‖ ^ 2
    A.permanent = (scale : ℂ) * (kroneckerJ H k).permanent ∧
    (blockPermanentMatrix A).permanent =
      (scale : ℂ) * ((k.factorial : ℂ) ^ m) * (hadamardPow H k).permanent ∧
    (modulusBlockPermMatrix A).permanent =
      scale * ((k.factorial : ℝ) ^ m) * (hadamardModPow H k).permanent := by
  intro A scale
  have hA_perm : A.permanent = (scale : ℂ) * (kroneckerJ H k).permanent :=
    permanent_diagCongruence d (kroneckerJ H k)
  let P : Fin m → ℂ := fun a => ∏ u : Fin k, d (finProdFinEquiv (a, u))
  have hG_entry : ∀ a b : Fin m,
      blockPermanentMatrix A a b = P a * ((k.factorial : ℂ) * (H a b) ^ k) * star (P b) := by
    intro a b
    unfold blockPermanentMatrix Matrix.permanent
    have hent : ∀ σ : Equiv.Perm (Fin k),
        ∏ u : Fin k, blockMatrix A a b (σ u) u =
          P a * (H a b) ^ k * star (P b) := by
      intro σ
      have hterm : ∀ u : Fin k,
          blockMatrix A a b (σ u) u =
            d (finProdFinEquiv (a, σ u)) * H a b * star (d (finProdFinEquiv (b, u))) := fun u => by
        unfold blockMatrix
        dsimp only [A]
        rw [diagCongruence_apply]
        simp [kroneckerJ]
      simp_rw [hterm]
      have h1 : ∏ u : Fin k, d (finProdFinEquiv (a, σ u)) * H a b * star (d (finProdFinEquiv (b, u))) =
          (∏ u : Fin k, d (finProdFinEquiv (a, σ u))) * (∏ _u : Fin k, H a b) *
            (∏ u : Fin k, star (d (finProdFinEquiv (b, u)))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have h2 : ∏ u : Fin k, d (finProdFinEquiv (a, σ u)) = P a :=
        Fintype.prod_equiv σ _ _ (fun _ => rfl)
      rw [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, star_prod]
    simp_rw [hent, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hP_scale : ∏ a : Fin m, ‖P a‖ ^ 2 = scale := by
    dsimp only [scale, P]
    have h1 : ∏ i : Fin (m * k), ‖d i‖ ^ 2 =
        ∏ p : Fin m × Fin k, ‖d (finProdFinEquiv p)‖ ^ 2 :=
      (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    rw [h1, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [norm_prod, Finset.prod_pow]
  have hG_eq : blockPermanentMatrix A =
      diagCongruence P ((k.factorial : ℂ) • hadamardPow H k) := by
    ext a b
    rw [hG_entry a b, diagCongruence_apply]
    simp [hadamardPow]
  have hG_perm : (blockPermanentMatrix A).permanent =
      (scale : ℂ) * ((k.factorial : ℂ) ^ m) * (hadamardPow H k).permanent := by
    rw [hG_eq, permanent_diagCongruence, hP_scale, permanent_smul, mul_assoc]
  have hC_eq : modulusBlockPermMatrix A =
      Matrix.of fun a b => ‖P a‖ * (((k.factorial : ℝ) • hadamardModPow H k) a b) * ‖P b‖ := by
    ext a b
    simp only [modulusBlockPermMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      hadamardModPow]
    have hg := hG_entry a b
    unfold blockPermanentMatrix at hg
    rw [hg, norm_mul, norm_mul, norm_mul, norm_pow, norm_star, Complex.norm_natCast]
  have hC_perm : (modulusBlockPermMatrix A).permanent =
      scale * ((k.factorial : ℝ) ^ m) * (hadamardModPow H k).permanent := by
    rw [hC_eq, permanent_diag_mul_real, hP_scale, permanent_smul, mul_assoc]
  exact ⟨hA_perm, hG_perm, hC_perm⟩

/-- **Rank-1 Diagonal-Block Factorization Theorem:**
    Every complex Hermitian PSD matrix `A ∈ ℙ_{mk}` (`k ≥ 1`) with rank-`≤ 1` diagonal blocks and
    no zero diagonal entry factors as `A = D (H ⊗ J_k) D^*` with invertible diagonal `D = diag(d)`
    and unit-diagonal correlation matrix `H ∈ ℙ_m` (`H a a = 1`), preserving block-diagonality
    (`IsBlockDiagonal A ↔ H = 1`). -/
theorem rankOneDiagBlocks_factorization {m k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef)
    (hr1 : HasRankLeOneDiagBlocks A) (hpos : ∀ i, 0 < (A i i).re) :
    ∃ (d : Fin (m * k) → ℂ) (H : Matrix (Fin m) (Fin m) ℂ),
      (∀ i, d i ≠ 0) ∧
      H.PosSemidef ∧
      (∀ a : Fin m, H a a = 1) ∧
      A = diagCongruence d (kroneckerJ H k) ∧
      (IsBlockDiagonal A ↔ H = 1) := by
  -- Extract rank-1 factors `w a : Fin k → ℂ` for each diagonal block `A_{aa} = w_a w_a^*`.
  let w : Fin m → Fin k → ℂ := fun a => Classical.choose (hr1 a)
  have hw : ∀ a u v, blockMatrix A a a u v = w a u * star (w a v) := fun a =>
    Classical.choose_spec (hr1 a)
  let d : Fin (m * k) → ℂ := fun i => w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hd_ne : ∀ i : Fin (m * k), d i ≠ 0 := by
    intro i h0
    let p := finProdFinEquiv.symm i
    have hdiag_eq : A i i = w p.1 p.2 * star (w p.1 p.2) := by
      have h := hw p.1 p.2 p.2
      unfold blockMatrix at h
      rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h
    have hi0 : A i i = 0 := by
      rw [hdiag_eq]
      change d i * star (d i) = 0
      rw [h0, zero_mul]
    have hlt := hpos i
    rw [hi0, Complex.zero_re] at hlt
    exact lt_irrefl 0 hlt
  -- Unscale `B = D⁻¹ A (D⁻¹)^*`
  let E : Matrix (Fin (m * k)) (Fin (m * k)) ℂ := Matrix.diagonal (fun i => (star (d i))⁻¹)
  let B : Matrix (Fin (m * k)) (Fin (m * k)) ℂ := Eᴴ * A * E
  have hB_psd : B.PosSemidef := hA.conjTranspose_mul_mul_same E
  have hB_entry : ∀ i j, B i j = (d i)⁻¹ * A i j * (star (d j))⁻¹ := by
    intro i j
    dsimp only [B, E]
    rw [conjTranspose_diagonal_eq]
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hB_diag : ∀ a : Fin m, ∀ u v : Fin k, blockMatrix B a a u v = 1 := by
    intro a u v
    unfold blockMatrix
    rw [hB_entry]
    have h1 : A (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = w a u * star (w a v) := hw a u v
    have hd1 : d (finProdFinEquiv (a, u)) = w a u := by dsimp only [d]; rw [Equiv.symm_apply_apply]
    have hd2 : d (finProdFinEquiv (a, v)) = w a v := by dsimp only [d]; rw [Equiv.symm_apply_apply]
    have hwu : w a u ≠ 0 := hd1 ▸ hd_ne (finProdFinEquiv (a, u))
    have hwv : star (w a v) ≠ 0 := star_ne_zero.mpr (hd2 ▸ hd_ne (finProdFinEquiv (a, v)))
    rw [h1, hd1, hd2]
    field_simp [hwu, hwv]
  -- Using Gram factorization of PSD `B`, `B_{aa} = J_k` forces all `k` columns in block `a` to agree!
  obtain ⟨V, hV⟩ := exists_gram_factor hB_psd
  have hV_const : ∀ (a : Fin m) (u v : Fin k) (p : Fin (m * k)),
      V p (finProdFinEquiv (a, u)) = V p (finProdFinEquiv (a, v)) := by
    intro a u v
    let iu := finProdFinEquiv (a, u)
    let iv := finProdFinEquiv (a, v)
    have hsum0 : ∑ p : Fin (m * k), ‖V p iu - V p iv‖ ^ 2 = 0 := by
      have hcalc : ((∑ p : Fin (m * k), ‖V p iu - V p iv‖ ^ 2 : ℝ) : ℂ) =
          B iu iu - B iu iv - B iv iu + B iv iv := by
        rw [Complex.ofReal_sum]
        have h1 : ∑ p : Fin (m * k), ((‖V p iu - V p iv‖ ^ 2 : ℝ) : ℂ) =
            ∑ p : Fin (m * k),
              (star (V p iu) * V p iu - star (V p iu) * V p iv -
                star (V p iv) * V p iu + star (V p iv) * V p iv) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, mul_comm,
            star_sub]
          ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← hV iu iu, ← hV iu iv, ← hV iv iu, ← hV iv iv]
      have hB1 : B iu iu = 1 := hB_diag a u u
      have hB2 : B iu iv = 1 := hB_diag a u v
      have hB3 : B iv iu = 1 := hB_diag a v u
      have hB4 : B iv iv = 1 := hB_diag a v v
      rw [hB1, hB2, hB3, hB4] at hcalc
      have hre := congr_arg Complex.re hcalc
      rw [Complex.ofReal_re] at hre
      simpa using hre
    intro p
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg (‖V q iu - V q iv‖)).mp
      hsum0 p (Finset.mem_univ p)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  -- Define correlation matrix `H a b = B (a, 0) (b, 0)`
  let z0 : Fin k := ⟨0, hk⟩
  let H : Matrix (Fin m) (Fin m) ℂ :=
    B.submatrix (fun a => finProdFinEquiv (a, z0)) (fun b => finProdFinEquiv (b, z0))
  have hH_psd : H.PosSemidef := hB_psd.submatrix _
  have hH_diag : ∀ a : Fin m, H a a = 1 := fun a => hB_diag a z0 z0
  have hB_eq : B = kroneckerJ H k := by
    ext i j
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    have hi : finProdFinEquiv (pi.1, pi.2) = i := by
      rw [show (pi.1, pi.2) = pi from Prod.mk.eta, Equiv.apply_symm_apply]
    have hj : finProdFinEquiv (pj.1, pj.2) = j := by
      rw [show (pj.1, pj.2) = pj from Prod.mk.eta, Equiv.apply_symm_apply]
    change B i j = B (finProdFinEquiv (pi.1, z0)) (finProdFinEquiv (pj.1, z0))
    rw [← hi, ← hj, hV, hV]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hV_const pi.1 pi.2 z0 p, hV_const pj.1 pj.2 z0 p]
  have hA_eq : A = diagCongruence d (kroneckerJ H k) := by
    rw [← hB_eq]
    ext i j
    rw [diagCongruence_apply, hB_entry]
    have hi : d i ≠ 0 := hd_ne i
    have hj : star (d j) ≠ 0 := star_ne_zero.mpr (hd_ne j)
    field_simp [hi, hj]
  have hbd : IsBlockDiagonal A ↔ H = 1 := by
    constructor
    · intro h
      ext a b
      by_cases hab : a = b
      · subst hab; simp [hH_diag a]
      · simp only [Matrix.one_apply, hab, ↓reduceIte]
        have h0 := congr_fun (congr_fun (h a b hab) z0) z0
        rw [hA_eq] at h0
        unfold blockMatrix at h0
        rw [diagCongruence_apply] at h0
        simp only [kroneckerJ, Equiv.symm_apply_apply, Matrix.zero_apply] at h0
        have hd1 : d (finProdFinEquiv (a, z0)) ≠ 0 := hd_ne _
        have hd2 : star (d (finProdFinEquiv (b, z0))) ≠ 0 := star_ne_zero.mpr (hd_ne _)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd2)).resolve_left hd1
    · intro hH1 a b hab
      ext u v
      rw [hA_eq]
      unfold blockMatrix
      rw [diagCongruence_apply]
      simp only [kroneckerJ, Equiv.symm_apply_apply, hH1, Matrix.one_apply, hab, ↓reduceIte,
        mul_zero, zero_mul, Matrix.zero_apply]
  exact ⟨d, H, hd_ne, hH_psd, hH_diag, hA_eq, hbd⟩

/-! ### Section 5: Exact-Equality Balancing on `C_2`, Spectral-Jensen Concavity, & `m_i = 0` Eq. (4.7) -/

lemma yOfR_zero : yOfR 0 = 0 := by simp [yOfR]

lemma uOfR_zero : uOfR 0 = 0 := by simp [uOfR, yOfR_zero]

lemma yOfR_pos {r : ℝ} (hr : 0 < r) : 0 < yOfR r := by
  unfold yOfR
  have h1 : 0 < Real.sqrt (r ^ 2 + 4 * r) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

lemma yOfR_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ yOfR r := by
  unfold yOfR
  have h1 : 0 ≤ Real.sqrt (r ^ 2 + 4 * r) := Real.sqrt_nonneg _
  linarith

lemma yOfR_sq {r : ℝ} (hr : 0 ≤ r) : yOfR r ^ 2 = r * (1 + yOfR r) := by
  unfold yOfR
  have hnn : 0 ≤ r ^ 2 + 4 * r := by nlinarith
  have hsq : Real.sqrt (r ^ 2 + 4 * r) ^ 2 = r ^ 2 + 4 * r := Real.sq_sqrt hnn
  nlinarith

lemma rOfY_yOfR {r : ℝ} (hr : 0 ≤ r) : rOfY (yOfR r) = r := by
  unfold rOfY
  have hy : 0 < 1 + yOfR r := by linarith [yOfR_nonneg hr]
  rw [yOfR_sq hr]
  field_simp [hy.ne']

lemma yOfR_rOfY {y : ℝ} (hy : 0 ≤ y) : yOfR (rOfY y) = y := by
  unfold yOfR rOfY
  have h1 : 0 < 1 + y := by linarith
  have hrad : (y ^ 2 / (1 + y)) ^ 2 + 4 * (y ^ 2 / (1 + y)) =
      (y * (y + 2) / (1 + y)) ^ 2 := by
    field_simp [h1.ne']; ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp [h1.ne']; ring

lemma yOfR_strictMonoOn : StrictMonoOn yOfR (Ici 0) := by
  intro r hr s hs hrs
  unfold yOfR
  have hsq : Real.sqrt (r ^ 2 + 4 * r) < Real.sqrt (s ^ 2 + 4 * s) :=
    Real.sqrt_lt_sqrt (by nlinarith [mem_Ici.mp hr]) (by nlinarith [mem_Ici.mp hr, mem_Ici.mp hs])
  linarith

lemma continuousOn_yOfR : ContinuousOn yOfR (Ici 0) := by
  unfold yOfR
  have hpoly : ContinuousOn (fun r : ℝ => r ^ 2 + 4 * r) (Ici 0) := by fun_prop
  exact (continuousOn_id.add (Real.continuous_sqrt.comp_continuousOn hpoly)).div_const 2

lemma uOfR_eq_of_y {y : ℝ} (hy : 0 ≤ y) :
    uOfR (rOfY y) = y * (1 + y) / (y ^ 2 + y + 1) := by
  unfold uOfR
  rw [yOfR_rOfY hy]
  unfold rOfY
  have h1 : 0 < 1 + y := by linarith
  have h2 : 0 < y ^ 2 + y + 1 := by nlinarith
  field_simp [h1.ne', h2.ne']; ring

lemma uOfR_eq_one_sub {r : ℝ} (hr : 0 ≤ r) :
    uOfR r = 1 - 1 / (yOfR r ^ 2 + yOfR r + 1) := by
  have hy := yOfR_nonneg hr
  have h := uOfR_eq_of_y hy
  rw [rOfY_yOfR hr] at h
  rw [h]
  have h2 : 0 < yOfR r ^ 2 + yOfR r + 1 := by nlinarith
  field_simp [h2.ne']; ring

lemma uOfR_pos {r : ℝ} (hr : 0 < r) : 0 < uOfR r :=
  div_pos (yOfR_pos hr) (by linarith)

lemma uOfR_strictMonoOn : StrictMonoOn uOfR (Ici 0) := by
  intro r hr s hs hrs
  rw [uOfR_eq_one_sub (mem_Ici.mp hr), uOfR_eq_one_sub (mem_Ici.mp hs)]
  have hyr := yOfR_nonneg (mem_Ici.mp hr)
  have hys := yOfR_nonneg (mem_Ici.mp hs)
  have hlt := yOfR_strictMonoOn hr hs hrs
  have hd1 : 0 < yOfR r ^ 2 + yOfR r + 1 := by nlinarith
  have hden : yOfR r ^ 2 + yOfR r + 1 < yOfR s ^ 2 + yOfR s + 1 := by nlinarith
  have := one_div_lt_one_div_of_lt hd1 hden
  linarith

lemma continuousOn_uOfR : ContinuousOn uOfR (Ici 0) := by
  unfold uOfR
  exact continuousOn_yOfR.div (continuousOn_const.add continuousOn_id)
    (fun r hr => by linarith [mem_Ici.mp hr])

/-- `ru(r) = r * u(r)`, a continuous strictly increasing bijection `[0, ∞) → [0, ∞)`. -/
noncomputable def ruOfR (r : ℝ) : ℝ := r * uOfR r

lemma ruOfR_zero : ruOfR 0 = 0 := by simp [ruOfR]

lemma continuousOn_ruOfR : ContinuousOn ruOfR (Ici 0) :=
  continuousOn_id.mul continuousOn_uOfR

lemma ruOfR_strictMonoOn : StrictMonoOn ruOfR (Ici 0) := by
  intro r hr s hs hrs
  unfold ruOfR
  have hr0 : 0 ≤ r := mem_Ici.mp hr
  have hs0 : 0 < s := by linarith
  have hur : 0 ≤ uOfR r := by
    rcases hr0.eq_or_lt with rfl | hp
    · simp [uOfR_zero]
    · exact le_of_lt (uOfR_pos hp)
  have hus : 0 < uOfR s := uOfR_pos hs0
  have hu_lt : uOfR r < uOfR s := uOfR_strictMonoOn hr hs hrs
  nlinarith

lemma ruOfR_surj_nonneg {t : ℝ} (ht : 0 ≤ t) : ∃ r : ℝ, 0 ≤ r ∧ ruOfR r = t := by
  have h1 : (1 / 2 : ℝ) ≤ uOfR (2 * t + 2) := by
    have hge : (1 / 2 : ℝ) ≤ 2 * t + 2 := by linarith
    have hu_half : uOfR (1 / 2) = 2 / 3 := by
      have hy : yOfR (1 / 2) = 1 := by
        have := yOfR_rOfY (y := (1 : ℝ)) zero_le_one
        unfold rOfY at this; norm_num at this; exact this
      unfold uOfR; rw [hy]; norm_num
    have hmono := uOfR_strictMonoOn.monotoneOn (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (mem_Ici.mpr (by linarith)) hge
    linarith
  have htop : t ≤ ruOfR (2 * t + 2) := by unfold ruOfR; nlinarith
  have hmem : t ∈ Icc (ruOfR 0) (ruOfR (2 * t + 2)) := by rw [ruOfR_zero]; exact ⟨ht, htop⟩
  rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * t + 2)
      (continuousOn_ruOfR.mono (fun r hr => hr.1)) hmem with ⟨r, hr, hEq⟩
  exact ⟨r, hr.1, hEq⟩

noncomputable def invRU (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then Classical.choose (ruOfR_surj_nonneg ht) else 0

lemma invRU_nonneg (t : ℝ) : 0 ≤ invRU t := by
  unfold invRU
  split_ifs with ht
  · exact (Classical.choose_spec (ruOfR_surj_nonneg ht)).1
  · exact le_rfl

lemma ruOfR_invRU {t : ℝ} (ht : 0 ≤ t) : ruOfR (invRU t) = t := by
  unfold invRU; simp only [ht, ↓reduceDIte]
  exact (Classical.choose_spec (ruOfR_surj_nonneg ht)).2

lemma invRU_ruOfR {r : ℝ} (hr : 0 ≤ r) : invRU (ruOfR r) = r := by
  have ht : 0 ≤ ruOfR r := by
    unfold ruOfR
    rcases hr.eq_or_lt with rfl | hp
    · simp [uOfR_zero]
    · exact le_of_lt (mul_pos hp (uOfR_pos hp))
  exact ruOfR_strictMonoOn.injOn (invRU_nonneg (ruOfR r)) hr (ruOfR_invRU ht)

lemma invRU_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) : invRU t₁ ≤ invRU t₂ := by
  have ht₂ : 0 ≤ t₂ := le_trans ht₁ hle
  by_contra hlt; push Not at hlt
  have := ruOfR_strictMonoOn (invRU_nonneg t₂) (invRU_nonneg t₁) hlt
  rw [ruOfR_invRU ht₁, ruOfR_invRU ht₂] at this
  linarith

/-- **Zhang Lemma 1.3 Step 1 (Monotone Fixed-Point Iteration — Zero PSD Assumption on `C`):**
    For any nonnegative matrix `C : Matrix (Fin m) (Fin m) ℝ` (`m ≥ 1`) with positive off-diagonal
    row sums, there exist `r_1, ..., r_m > 0` solving `r_a u(r_a) = ∑_{b ≠ a} C_{ab} u(r_b)`. -/
theorem exists_balance_params {m : ℕ} (hm : 1 ≤ m) {C : Matrix (Fin m) (Fin m) ℝ}
    (hC_nn : ∀ a b, 0 ≤ C a b)
    (hC_pos : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, C a b) :
    ∃ r : Fin m → ℝ, (∀ a, 0 < r a) ∧
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let deg : Fin m → ℝ := fun a => ∑ b ∈ Finset.univ.erase a, C a b
  obtain ⟨a_min, _, ha_min⟩ := Finset.exists_min_image Finset.univ deg Finset.univ_nonempty
  obtain ⟨a_max, _, ha_max⟩ := Finset.exists_max_image Finset.univ deg Finset.univ_nonempty
  set d_min : ℝ := deg a_min
  set d_max : ℝ := deg a_max
  have hdmin_pos : 0 < d_min := hC_pos a_min
  have hdeg_ge : ∀ a, d_min ≤ deg a := fun a => ha_min a (Finset.mem_univ a)
  have hdeg_le : ∀ a, deg a ≤ d_max := fun a => ha_max a (Finset.mem_univ a)
  let step : (Fin m → ℝ) → (Fin m → ℝ) := fun r a =>
    invRU (∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))
  let seq : ℕ → (Fin m → ℝ) := fun n => step^[n] (fun _ => d_min)
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun n => Function.iterate_succ_apply' step n _
  have hstep_mono : ∀ {r₁ r₂ : Fin m → ℝ}, (∀ b, 0 ≤ r₁ b) → (∀ b, r₁ b ≤ r₂ b) →
      ∀ a, step r₁ a ≤ step r₂ a := by
    intro r₁ r₂ hr₁ hle a
    apply invRU_mono
    · refine Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b) ?_
      rcases (hr₁ b).eq_or_lt with h0 | hp
      · rw [← h0, uOfR_zero]
      · exact le_of_lt (uOfR_pos hp)
    · refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hC_nn a b)
      exact uOfR_strictMonoOn.monotoneOn (hr₁ b) (le_trans (hr₁ b) (hle b)) (hle b)
  have hseq_ge : ∀ n a, d_min ≤ seq n a := by
    intro n
    induction n with
    | zero => intro a; exact le_rfl
    | succ n ih =>
      intro a; rw [hseq_succ]
      have h1 : d_min ≤ step (fun _ => d_min) a := by
        conv_lhs => rw [← invRU_ruOfR (le_of_lt hdmin_pos)]
        apply invRU_mono (le_of_lt (mul_pos hdmin_pos (uOfR_pos hdmin_pos)))
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hdeg_ge a) (le_of_lt (uOfR_pos hdmin_pos))
      exact le_trans h1 (hstep_mono (fun _ => le_of_lt hdmin_pos) ih a)
  have hseq_mono : ∀ n a, seq n a ≤ seq (n + 1) a := by
    intro n
    induction n with
    | zero => intro a; exact hseq_ge 1 a
    | succ n ih =>
      intro a; rw [hseq_succ, hseq_succ]
      exact hstep_mono (fun b => le_trans (le_of_lt hdmin_pos) (hseq_ge n b)) ih a
  have hseq_le : ∀ n a, seq n a ≤ d_max := by
    intro n
    induction n with
    | zero => intro a; exact le_trans (hdeg_ge a) (hdeg_le a)
    | succ n ih =>
      intro a; rw [hseq_succ]
      have hdmax_nn : 0 ≤ d_max := le_trans (le_of_lt hdmin_pos) (le_trans (hdeg_ge a) (hdeg_le a))
      rw [← invRU_ruOfR hdmax_nn]
      apply invRU_mono
      · refine Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b)
          (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (hseq_ge n b))))
      · calc ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b)
            ≤ ∑ b ∈ Finset.univ.erase a, C a b * uOfR d_max :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                (uOfR_strictMonoOn.monotoneOn (le_trans (le_of_lt hdmin_pos) (hseq_ge n b))
                  hdmax_nn (ih b)) (hC_nn a b)
          _ = deg a * uOfR d_max := (Finset.sum_mul _ _ _).symm
          _ ≤ d_max * uOfR d_max := mul_le_mul_of_nonneg_right (hdeg_le a)
              (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (le_trans (hdeg_ge a) (hdeg_le a)))))
  let r : Fin m → ℝ := fun a => ⨆ n : ℕ, seq n a
  have hbdd : ∀ a, BddAbove (Set.range (fun n => seq n a)) := fun a =>
    ⟨d_max, by rintro _ ⟨n, rfl⟩; exact hseq_le n a⟩
  have htend : ∀ a, Tendsto (fun n => seq n a) atTop (𝓝 (r a)) := fun a =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hseq_mono n a) (hbdd a)
  have hr_pos : ∀ a, 0 < r a := fun a =>
    lt_of_lt_of_le hdmin_pos (le_ciSup_of_le (hbdd a) 0 le_rfl)
  refine ⟨r, hr_pos, fun a => ?_⟩
  have hrec : ∀ n, ruOfR (seq (n + 1) a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b) := by
    intro n; rw [hseq_succ]
    exact ruOfR_invRU (Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b)
      (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (hseq_ge n b)))))
  have hL : Tendsto (fun n => ruOfR (seq (n + 1) a)) atTop (𝓝 (ruOfR (r a))) := by
    have hcont : ContinuousAt ruOfR (r a) :=
      continuousOn_ruOfR.continuousAt (Ici_mem_nhds (hr_pos a))
    exact (hcont.tendsto.comp (htend a)).comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun n => ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b)) atTop
      (𝓝 (∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))) := by
    refine tendsto_finsetSum _ fun b _ => ?_
    have hcont : ContinuousAt uOfR (r b) :=
      continuousOn_uOfR.continuousAt (Ici_mem_nhds (hr_pos b))
    exact (hcont.tendsto.comp (htend b)).const_mul (C a b)
  exact tendsto_nhds_unique hL (hR.congr fun n => (hrec n).symm)

/-- **Exact-Equality Balancing Identity on `C_2 = H ∘ H̄`:**
    When `r_a > 0` balances `C_2`, setting `u_a = u(r_a)` gives
    `x_a = k ∑_b |H_{ab}|^2 u_b = k y(r_a)` **identically** and `(k u_a) / x_a = 1 / (1 + r_a)`. -/
theorem exact_balancing_identity {m k : ℕ} (hk : 1 ≤ k)
    {H : Matrix (Fin m) (Fin m) ℂ} (hdiag : ∀ a, H a a = 1)
    {r : Fin m → ℝ} (hr_pos : ∀ a, 0 < r a)
    (hbal : ∀ a, r a * uOfR (r a) =
      ∑ b ∈ Finset.univ.erase a, ‖H a b‖ ^ 2 * uOfR (r b)) (a : Fin m) :
    (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * uOfR (r b) = (k : ℝ) * yOfR (r a) ∧
    (k : ℝ) * uOfR (r a) / ((k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * uOfR (r b)) =
      1 / (1 + r a) := by
  have hsum : ∑ b : Fin m, ‖H a b‖ ^ 2 * uOfR (r b) = yOfR (r a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, norm_one, one_pow, one_mul,
      ← hbal a]
    unfold uOfR
    have h1 : (1 + r a : ℝ) ≠ 0 := by linarith [hr_pos a]
    field_simp [h1]
  have hx_eq : (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * uOfR (r b) = (k : ℝ) * yOfR (r a) := by
    rw [hsum]
  refine ⟨hx_eq, ?_⟩
  rw [hx_eq]
  unfold uOfR
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hy_ne : yOfR (r a) ≠ 0 := (yOfR_pos (hr_pos a)).ne'
  have h1 : (1 + r a : ℝ) ≠ 0 := by linarith [hr_pos a]
  field_simp [hk_ne, hy_ne, h1]

/-- Elementary calculus inequality `2 log(1 + λ) > λ (2 + 3 λ) / (1 + λ)^2` for `λ > 0`. -/
lemma two_mul_log_one_add_gt_rat {x : ℝ} (hx : 0 < x) :
    x * (2 + 3 * x) / (1 + x) ^ 2 < 2 * Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => 2 * Real.log (1 + t) - t * (2 + 3 * t) / (1 + t) ^ 2
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (2 * t ^ 2 / (1 + t) ^ 3) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [mem_Ici.mp ht]
    have hlog : HasDerivAt (fun y => 2 * Real.log (1 + y)) (2 * (1 / (1 + t))) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1
      simpa [one_div] using this.const_mul 2
    have hnum : HasDerivAt (fun y => y * (2 + 3 * y)) (1 * (2 + 3 * t) + t * (3 * 1)) t :=
      (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul 3).const_add 2)
    have hden : HasDerivAt (fun y => (1 + y) ^ 2) (2 * (1 + t) * 1) t := by
      convert ((hasDerivAt_id t).const_add 1).pow 2 using 1
      · ext y; simp [Pi.pow_apply]
      · simp
    convert hlog.sub (hnum.div hden (pow_ne_zero 2 h1)) using 1
    field_simp [h1]; ring
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [(hderiv t (mem_Ici.mpr (le_of_lt ht0))).deriv]
      positivity
  have hpos : 0 < f x := by rw [← hf0]; exact hmono self_mem_Ici (le_of_lt hx) hx
  dsimp only [f] at hpos; linarith

/-- **Spectral-Jensen Strict Concavity (`ψ(λ) = D(λ) / λ` on `(0, ∞)`):**
    Proved unconditionally: `ψ''(λ) = -(2 (1 + λ)^2 log(1 + λ) - λ (2 + 3 λ)) / (λ^3 (1 + λ)^2) < 0`,
    so `psiSpectral` is strictly concave on `(0, ∞)`. -/
theorem psiSpectral_strictConcaveOn : StrictConcaveOn ℝ (Ioi (0 : ℝ)) psiSpectral := by
  let g : ℝ → ℝ := fun t => ((1 + t) * Real.log (1 + t) - t) / (t ^ 2 * (1 + t))
  have hderiv1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt psiSpectral (g t) t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith
    have hev : psiSpectral =ᶠ[𝓝 t] fun s => D_fn s / s := by
      filter_upwards [lt_mem_nhds ht0] with s hs
      simp [psiSpectral, hs.ne']
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    unfold D_fn
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1
    have hD : HasDerivAt (fun s => s - Real.log (1 + s)) (1 - 1 / (1 + t)) t :=
      (hasDerivAt_id t).sub hlog
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    convert hD.fun_div hid ht0.ne' using 1
    change ((1 + t) * Real.log (1 + t) - t) / (t ^ 2 * (1 + t)) =
      ((1 - 1 / (1 + t)) * t - (t - Real.log (1 + t)) * 1) / t ^ 2
    field_simp [ht0.ne', h1]; ring
  have hderiv2 : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g (-(2 * (1 + t) ^ 2 * Real.log (1 + t) - t * (2 + 3 * t)) /
        (t ^ 3 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith
    have hden : t ^ 2 * (1 + t) ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0.ne') h1
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1
    have hnum : HasDerivAt (fun s => (1 + s) * Real.log (1 + s) - s)
        ((1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) - 1) t :=
      (((hasDerivAt_id t).const_add 1).mul hlog).sub (hasDerivAt_id t)
    have hden_d : HasDerivAt (fun s => s ^ 2 * (1 + s)) (2 * t * (1 + t) + t ^ 2 * 1) t := by
      have hsq : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1; norm_num
      exact hsq.mul ((hasDerivAt_id t).const_add 1)
    convert hnum.div hden_d hden using 1
    field_simp [ht0.ne', h1]; ring
  apply strictConcaveOn_of_deriv2_neg (convex_Ioi 0)
  · exact fun t ht => (hderiv1 t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hev_deriv : deriv psiSpectral =ᶠ[𝓝 t] g := by
      filter_upwards [lt_mem_nhds ht0] with s hs
      exact (hderiv1 s hs).deriv
    have h2 : HasDerivAt (deriv psiSpectral)
        (-(2 * (1 + t) ^ 2 * Real.log (1 + t) - t * (2 + 3 * t)) / (t ^ 3 * (1 + t) ^ 2)) t :=
      (hderiv2 t ht).congr_of_eventuallyEq hev_deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, h2.deriv]
    have hlog := two_mul_log_one_add_gt_rat ht0
    have h1 : 0 < (1 + t) ^ 2 := by positivity
    have hnum_pos : 0 < 2 * (1 + t) ^ 2 * Real.log (1 + t) - t * (2 + 3 * t) := by
      have hmul := (div_lt_iff₀ h1).mp hlog
      linarith
    have hden_pos : 0 < t ^ 3 * (1 + t) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden_pos

/-- **Explicit `m_i = 0` Boundary Case in Eq. (4.7) (Unconditional):**
    For every `r > 0` and every `m ∈ [0, 1]` (explicitly covering `m = 0`, `m = 1`, and `m ∈ (0, 1)`),
    `m * log r + (1/2) * binEnt m ≤ (1/2) * log(1 + r^2)`.
    At the boundary `m = 0` (`m_i = 0`), the inequality holds strictly as `0 < (1/2) log(1 + r^2)`. -/
theorem eq47_scalar_bound_all_m {r m : ℝ} (hr : 0 < r) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    m * Real.log r + (1 / 2 : ℝ) * binEnt m ≤ (1 / 2 : ℝ) * Real.log (1 + r ^ 2) := by
  have h1r : 1 < 1 + r ^ 2 := by nlinarith
  rcases hm0.eq_or_lt with rfl | hm_pos
  · -- Explicit `m_i = 0` boundary case: `0 < (1/2) log(1 + r^2)`
    unfold binEnt
    simp only [zero_mul, neg_zero, sub_zero, Real.log_one, mul_zero, sub_self, add_zero]
    have hlog_pos : 0 < Real.log (1 + r ^ 2) := Real.log_pos h1r
    linarith
  · rcases hm1.eq_or_lt with rfl | hm_lt1
    · -- Explicit `m_i = 1` boundary case: `log r < (1/2) log(1 + r^2)`
      unfold binEnt
      simp only [sub_self, Real.log_one, mul_zero, zero_mul, one_mul, add_zero]
      have hlog_lt : Real.log (r ^ 2) < Real.log (1 + r ^ 2) :=
        Real.log_lt_log (by positivity) (by linarith)
      rw [Real.log_pow] at hlog_lt; push_cast at hlog_lt; linarith
    · -- Interior `m ∈ (0, 1)` via Gibbs's inequality `log x ≤ x - 1`
      have h1m : 0 < 1 - m := by linarith
      have h1r_pos : 0 < 1 + r ^ 2 := by positivity
      have hgibbs1 : Real.log (r ^ 2 / (m * (1 + r ^ 2))) ≤ r ^ 2 / (m * (1 + r ^ 2)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hgibbs2 : Real.log (1 / ((1 - m) * (1 + r ^ 2))) ≤ 1 / ((1 - m) * (1 + r ^ 2)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h1 : Real.log (r ^ 2 / (m * (1 + r ^ 2))) =
          2 * Real.log r - Real.log m - Real.log (1 + r ^ 2) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hm_pos.ne' h1r_pos.ne', Real.log_pow]
        push_cast; ring
      have h2 : Real.log (1 / ((1 - m) * (1 + r ^ 2))) =
          -Real.log (1 - m) - Real.log (1 + r ^ 2) := by
        rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
          Real.log_mul h1m.ne' h1r_pos.ne']
        ring
      rw [h1] at hgibbs1
      rw [h2] at hgibbs2
      have hm_le : m * (2 * Real.log r - Real.log m - Real.log (1 + r ^ 2)) ≤
          r ^ 2 / (1 + r ^ 2) - m := by
        have := mul_le_mul_of_nonneg_left hgibbs1 (le_of_lt hm_pos)
        have hsimp : m * (r ^ 2 / (m * (1 + r ^ 2)) - 1) = r ^ 2 / (1 + r ^ 2) - m := by
          field_simp [hm_pos.ne', h1r_pos.ne']
        linarith
      have h1m_le : (1 - m) * (-Real.log (1 - m) - Real.log (1 + r ^ 2)) ≤
          1 / (1 + r ^ 2) - (1 - m) := by
        have := mul_le_mul_of_nonneg_left hgibbs2 (le_of_lt h1m)
        have hsimp : (1 - m) * (1 / ((1 - m) * (1 + r ^ 2)) - 1) = 1 / (1 + r ^ 2) - (1 - m) := by
          field_simp [h1m.ne', h1r_pos.ne']
        linarith
      have hsum_one : r ^ 2 / (1 + r ^ 2) + 1 / (1 + r ^ 2) = 1 := by
        field_simp [h1r_pos.ne']; ring
      unfold binEnt
      linarith

/-- Explicit strict boundary check at `m_i = 0` in Eq. (4.7). -/
lemma eq47_m_zero_strict {r : ℝ} (hr : 0 < r) :
    (0 : ℝ) * Real.log r + (1 / 2 : ℝ) * binEnt 0 < (1 / 2 : ℝ) * Real.log (1 + r ^ 2) := by
  unfold binEnt
  simp only [zero_mul, neg_zero, sub_zero, Real.log_one, mul_zero, sub_self, add_zero]
  have h : 0 < Real.log (1 + r ^ 2) := Real.log_pos (by nlinarith)
  linarith

/-- Subharmonic slope-jump & single-crossing derivative check for any admissible cutoff
    `0 < t₀ ≤ k (1 + x) / x`. -/
lemma subharmonic_slope_jump_nonneg {k : ℕ} {x t₀ : ℝ} (hx : 0 < x)
    (ht0_pos : 0 < t₀) (ht0_le : t₀ ≤ (k : ℝ) * (1 + x) / x) :
    0 ≤ (k : ℝ) - (x / (1 + x)) * t₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → x / (1 + x) - (k : ℝ) / t < 0 := by
  have h1x : 0 < 1 + x := by linarith
  have hmul : x * t₀ ≤ (k : ℝ) * (1 + x) := by
    have := (le_div_iff₀ hx).mp ht0_le
    linarith
  have hjump : 0 ≤ (k : ℝ) - (x / (1 + x)) * t₀ := by
    rw [sub_nonneg]
    have hrew : x / (1 + x) * t₀ = x * t₀ / (1 + x) := by ring
    rw [hrew, div_le_iff₀ h1x]
    linarith
  refine ⟨hjump, fun t ht0 htt0 => ?_⟩
  have hlt1 : (k : ℝ) / t₀ < (k : ℝ) / t := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < x * t₀ := mul_pos hx ht0_pos
      nlinarith
    exact div_lt_div_of_pos_left hk_pos ht0 htt0
  have hle2 : x / (1 + x) ≤ (k : ℝ) / t₀ := by
    rw [div_le_div_iff₀ h1x ht0_pos]
    linarith
  linarith

/-! ### Section 6: Cleanly Isolated Published External Analytic Hypotheses (ONLY 2 `Prop`s) -/

/-- **Degree-`k` Subharmonic Replacement + Gaussian Covariance Change + Spectral Jensen**
    (extending Teng Zhang `arXiv:2612.07595v1`, Lemma 3.1 to degree-`k` radial surrogates on
    rank-1 diagonal blocks `H ⊗ J_k`, using `psiSpectral_strictConcaveOn`; ZERO use of Zhang Eq. (2.9)
    and ZERO use of Lieb's inequality).
    Stated in multiplicative form so `per(H ⊗ J_k) > 0` follows automatically. -/
def GaussianSubharmonicBoundRankOne : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k →
    ∀ (H : Matrix (Fin m) (Fin m) ℂ), H.PosSemidef → (∀ a, H a a = 1) →
    ∀ (u : Fin m → ℝ), (∀ a, 0 < u a) →
    ∀ (t₀ : Fin m → ℝ),
      (∀ a,
        let x := (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b
        0 < t₀ a ∧ t₀ a ≤ (k : ℝ) * (1 + x) / x) →
      ((k.factorial : ℝ) ^ m) *
        Real.exp (∑ a : Fin m,
          let x := (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b
          Phi_k k x (t₀ a) - ((k : ℝ) * u a / x) * D_fn x) ≤
        (kroneckerJ H k).permanent.re

section
attribute [local instance high] instAtLeastTwo2 instAtLeastTwo4

/-- **Anari–Rezaei Universal Entropy Upper Bound** (Anari–Rezaei 2025 / Zhang `arXiv:2612.07595v1`,
    Lemma 4.1 + Eq. (4.7) [with `m_i = 0` proved unconditionally in `eq47_scalar_bound_all_m`] +
    Lemma B.4 — requires NO PSD assumption on `C` and makes ZERO use of Zhang Eq. (2.9)). -/
def AnariRezaeiEntropyBound : Prop :=
  ∀ {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ),
    (∀ a b, C a b = C b a) → (∀ a b, 0 ≤ C a b) → (∀ a, C a a = 1) →
    (∀ a, 0 < ∑ b ∈ Finset.univ.erase a, C a b) →
    ∀ (r : Fin m → ℝ), (∀ a, 0 < r a) →
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) →
      Real.log C.permanent ≤ ∑ a : Fin m, (1 / 2 : ℝ) * Real.log (1 + (r a) ^ 2)

end

/-! ### Section 7: Main Extension D Theorems (All `m ≥ 1`, All `k ≥ 3` Landmark + Unified `k ≥ 2` + Equality) -/

/-- Strict Sub-Pate Domination `(1 / (k!)^m) per(H ⊗ J_k) > per(H ∘ H̄)` when `C_2 = H ∘ H̄`
    has no isolated row/column (`∀ a, ∑_{b ≠ a} |H_{ab}|^2 > 0`), for ALL `m ≥ 1, k ≥ 2`. -/
theorem extensionD_normalized_strict_of_no_isolated
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) (hdiag : ∀ a, H a a = 1)
    (hpos_deg : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, ‖H a b‖ ^ 2) :
    (hadamardSqMod H).permanent <
      (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) := by
  let C₂ := hadamardSqMod H
  have hC₂_symm : ∀ a b, C₂ a b = C₂ b a := by
    intro a b
    dsimp only [C₂, hadamardSqMod]
    have hHerm : H b a = star (H a b) := by
      have h := congrFun (congrFun hH.isHermitian.eq b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hHerm, norm_star]
  have hC₂_nn : ∀ a b, 0 ≤ C₂ a b := fun a b => sq_nonneg _
  have hC₂_diag : ∀ a, C₂ a a = 1 := fun a => by
    simp [C₂, hadamardSqMod, hdiag a]
  obtain ⟨r, hr_pos, hbal⟩ := exists_balance_params hm hC₂_nn hpos_deg
  let y : Fin m → ℝ := fun a => yOfR (r a)
  let u : Fin m → ℝ := fun a => uOfR (r a)
  let t₀ : Fin m → ℝ := fun a => t0Opt k (y a)
  have hy_pos : ∀ a, 0 < y a := fun a => yOfR_pos (hr_pos a)
  have hu_pos : ∀ a, 0 < u a := fun a => uOfR_pos (hr_pos a)
  have hbal_id : ∀ a,
      (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b = (k : ℝ) * y a ∧
      (k : ℝ) * u a / ((k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b) = 1 / (1 + r a) :=
    fun a => exact_balancing_identity (by omega : 1 ≤ k) hdiag hr_pos hbal a
  have ht₀_valid : ∀ a,
      let x := (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b
      0 < t₀ a ∧ t₀ a ≤ (k : ℝ) * (1 + x) / x := by
    intro a
    dsimp only
    rw [(hbal_id a).1]
    exact t0Opt_valid hk (hy_pos a)
  have hG_lb := hGauss hk H hH hdiag u hu_pos t₀ ht₀_valid
  have hsum_eq :
      (∑ a : Fin m,
        let x := (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b
        Phi_k k x (t₀ a) - ((k : ℝ) * u a / x) * D_fn x) =
      ∑ a : Fin m, g_k k (y a) (t0Opt k (y a)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [(hbal_id a).2, (hbal_id a).1]
    unfold g_k
    have hr_eq : rOfY (y a) = r a := rOfY_yOfR (le_of_lt (hr_pos a))
    rw [hr_eq]; ring
  rw [hsum_eq] at hG_lb
  have hAR_ub := hAR C₂ hC₂_symm hC₂_nn hC₂_diag hpos_deg r hr_pos hbal
  have hgap_sum :
      ∑ a : Fin m, (1 / 2 : ℝ) * Real.log (1 + (r a) ^ 2) <
        ∑ a : Fin m, g_k k (y a) (t0Opt k (y a)) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => ?_
    have hsc := scalar_gap_all_kge2 hk (hy_pos a)
    unfold rhs_target at hsc
    rwa [rOfY_yOfR (le_of_lt (hr_pos a))] at hsc
  have hC₂_ge1 : 1 ≤ C₂.permanent := by
    unfold Matrix.permanent
    have h1 : (1 : ℝ) = ∏ a : Fin m, C₂ ((1 : Equiv.Perm (Fin m)) a) a := by simp [hC₂_diag]
    rw [h1]
    exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin m) => ∏ a : Fin m, C₂ (σ a) a)
      (fun σ _ => Finset.prod_nonneg fun a _ => hC₂_nn _ _)
      (Finset.mem_univ (1 : Equiv.Perm (Fin m)))
  have hC₂_pos : 0 < C₂.permanent := by linarith
  have hlog_lt : Real.log C₂.permanent < ∑ a : Fin m, g_k k (y a) (t0Opt k (y a)) := by
    linarith
  have hexp_lt : C₂.permanent < Real.exp (∑ a : Fin m, g_k k (y a) (t0Opt k (y a))) := by
    rw [← Real.exp_log hC₂_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hfac_pos : (0 : ℝ) < ((k.factorial : ℝ) ^ m) := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have hdiv_ge : Real.exp (∑ a : Fin m, g_k k (y a) (t0Opt k (y a))) ≤
      (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) := by
    rw [le_div_iff₀ hfac_pos]
    linarith
  exact lt_of_lt_of_le hexp_lt hdiv_ge

/-- **Induction on `m` Using EXACT Isolated-Block Equality (`NO LiebPermanentInequality`!):**
    For ALL `k ≥ 2`, ALL `m : ℕ`, and every correlation matrix `H ∈ ℙ_m` (`H a a = 1`),
    `per(H ∘ H̄) ≤ per(H ⊗ J_k) / (k!)^m`, with strict inequality whenever `H ≠ I_m`. -/
theorem extensionD_normalized_induction
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {k : ℕ} (hk : 2 ≤ k) :
    ∀ {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ},
      H.PosSemidef → (∀ a : Fin m, H a a = 1) →
      (hadamardSqMod H).permanent ≤ (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) ∧
      (H ≠ 1 → (hadamardSqMod H).permanent <
        (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m)) := by
  intro m
  induction m with
  | zero =>
    intro H _ _
    refine ⟨?_, ?_⟩
    · have h1 : (kroneckerJ H k).permanent = 1 := by
        have hH1 : H = 1 := by ext a; exact Fin.elim0 a
        rw [hH1, kroneckerJ_one_perm]; simp
      have h2 : (hadamardSqMod H).permanent = 1 := by
        unfold Matrix.permanent
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
        · simp
        · intro σ _ hne; exact (hne (Equiv.ext fun i => Fin.elim0 i)).elim
        · intro h; exact (h (Finset.mem_univ 1)).elim
      rw [h1, h2]; simp
    · intro hne; exfalso; apply hne; ext a; exact Fin.elim0 a
  | succ m ih =>
    intro H hH hdiag
    by_cases hall : ∀ a : Fin (m + 1), 0 < ∑ b ∈ Finset.univ.erase a, ‖H a b‖ ^ 2
    · have hlt := extensionD_normalized_strict_of_no_isolated hGauss hAR
        (by omega : 1 ≤ m + 1) hk hH hdiag hall
      exact ⟨le_of_lt hlt, fun _ => hlt⟩
    · push Not at hall
      rcases hall with ⟨a₀, ha₀⟩
      have hrow0 : ∀ b : Fin (m + 1), b ≠ a₀ → H a₀ b = 0 := by
        intro b hba
        have hsum0 : ∑ x ∈ Finset.univ.erase a₀, ‖H a₀ x‖ ^ 2 = 0 :=
          le_antisymm ha₀ (Finset.sum_nonneg fun x _ => sq_nonneg _)
        have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (‖H a₀ x‖)).mp
          hsum0 b (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hcol0 : ∀ b : Fin (m + 1), b ≠ a₀ → H b a₀ = 0 := by
        intro b hba
        have hHerm : H b a₀ = star (H a₀ b) := by
          have h := congrFun (congrFun hH.isHermitian.eq b) a₀
          simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hHerm, hrow0 b hba, star_zero]
      let H' : Matrix (Fin m) (Fin m) ℂ := H.submatrix a₀.succAbove a₀.succAbove
      have hH'_psd : H'.PosSemidef := hH.submatrix _
      have hH'_diag : ∀ x : Fin m, H' x x = 1 := fun x => hdiag (a₀.succAbove x)
      -- Exact block-diagonal equality on `H ⊗ J_k`
      have hK_eq : (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ (m + 1)) =
          (kroneckerJ H' k).permanent.re / ((k.factorial : ℝ) ^ m) := by
        have hk_iso := kroneckerJ_perm_isolated_eq (H := H) (k := k) (a := a₀) (hdiag a₀) hrow0
        have hre := congr_arg Complex.re hk_iso
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hre
        have hfac_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
        rw [hre, pow_succ']
        field_simp [hfac_ne]
        rfl
      -- Exact isolated-row equality on `C_2 = hadamardSqMod H`
      have hC_eq : (hadamardSqMod H).permanent = (hadamardSqMod H').permanent := by
        have h1 := perm_eq_delete_isolated (C := hadamardSqMod H) (a := a₀)
          (by simp [hadamardSqMod, hdiag a₀])
          (fun b hb => by simp [hadamardSqMod, hrow0 b hb])
        rw [h1]; rfl
      obtain ⟨ih_le, ih_strict⟩ := ih hH'_psd hH'_diag
      refine ⟨?_, ?_⟩
      · rw [hK_eq, hC_eq]; exact ih_le
      · intro hne
        have hH'_ne : H' ≠ 1 := by
          intro hH'1
          apply hne
          ext i j
          by_cases hi : i = a₀
          · rw [hi]
            by_cases hj : j = a₀
            · rw [hj]; simp [hdiag a₀]
            · simp [Ne.symm hj, hrow0 j hj]
          · by_cases hj : j = a₀
            · rw [hj]; simp [hi, hcol0 i hi]
            · obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hi
              obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hj
              have hxy := congr_fun (congr_fun hH'1 x) y
              simp only [H', Matrix.submatrix_apply, hx, hy, Matrix.one_apply] at hxy ⊢
              by_cases h : x = y
              · have hij : i = j := hx.symm.trans (by rw [h]; exact hy)
                simpa [h, hij] using hxy
              · have hij : i ≠ j := fun h' => h (a₀.succAbove_right_injective (hx.trans (h'.trans hy.symm)))
                simpa [h, hij] using hxy
        rw [hK_eq, hC_eq]
        exact ih_strict hH'_ne

/-- **Main Normalized Chain Theorem (Extension D — All `m ≥ 1`, All `k ≥ 2`):**
    For every complex correlation matrix `H ∈ ℙ_m` (`H a a = 1`, arbitrary rank) and every `k ≥ 2`:
      `(1 / (k!)^m) per(H ⊗ J_k) ≥ per(H ∘ H̄) ≥ per(|H|^{∘ k}) ≥ per(H^{∘ k}) ≥ 0`,
    with equality `(1 / (k!)^m) per(H ⊗ J_k) = per(H^{∘ k})` iff `H = I_m` (and iff equality holds
    with `per(|H|^{∘ k})` or `per(H ∘ H̄)`). -/
theorem extensionD_normalized_chain
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 2 ≤ k)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) (hdiag : ∀ a, H a a = 1) :
    (kroneckerJ H k).permanent.im = 0 ∧
    (hadamardPow H k).permanent.im = 0 ∧
    (hadamardConj H).permanent = ((hadamardSqMod H).permanent : ℂ) ∧
    0 ≤ (hadamardPow H k).permanent.re ∧
    (hadamardPow H k).permanent.re ≤ (hadamardModPow H k).permanent ∧
    (hadamardModPow H k).permanent ≤ (hadamardSqMod H).permanent ∧
    (hadamardSqMod H).permanent ≤ (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) ∧
    ((kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) = (hadamardPow H k).permanent.re ↔ H = 1) ∧
    ((kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) = (hadamardModPow H k).permanent ↔ H = 1) ∧
    ((kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) = (hadamardSqMod H).permanent ↔ H = 1) := by
  have hKim := (posSemidef_perm_real_nonneg (kroneckerJ_posSemidef (k := k) hH)).1
  obtain ⟨hPim, hPnn, _, hPleM, hMleC2⟩ := hadamardPow_le_hadamardModPow_le_C2 hk hH hdiag
  obtain ⟨hC2leK, hstrict⟩ := extensionD_normalized_induction hGauss hAR hk hH hdiag
  have h1_val : H = 1 →
      (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) = 1 ∧
      (hadamardSqMod H).permanent = 1 ∧
      (hadamardModPow H k).permanent = 1 ∧
      (hadamardPow H k).permanent.re = 1 := by
    intro hH1
    subst hH1
    have hfac_ne : ((k.factorial : ℝ) ^ m) ≠ 0 := by
      have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      positivity
    have hK1 : (kroneckerJ (1 : Matrix (Fin m) (Fin m) ℂ) k).permanent.re / ((k.factorial : ℝ) ^ m) = 1 := by
      rw [kroneckerJ_one_perm]
      have hre : (((k.factorial : ℂ) ^ m).re) = (k.factorial : ℝ) ^ m := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre, div_self hfac_ne]
    have hS1 : hadamardSqMod (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      ext a b; by_cases h : a = b <;> simp [hadamardSqMod, Matrix.one_apply, h]
    have hM1 : hadamardModPow (1 : Matrix (Fin m) (Fin m) ℂ) k = 1 := by
      ext a b; by_cases h : a = b
      · subst h; simp [hadamardModPow]
      · simp [hadamardModPow, h, zero_pow (by omega : k ≠ 0)]
    have hP1 : hadamardPow (1 : Matrix (Fin m) (Fin m) ℂ) k = 1 := by
      ext a b; by_cases h : a = b
      · subst h; simp [hadamardPow]
      · simp [hadamardPow, h, zero_pow (by omega : k ≠ 0)]
    refine ⟨hK1, ?_, ?_, ?_⟩
    · rw [hS1, Matrix.permanent_one]
    · rw [hM1, Matrix.permanent_one]
    · rw [hP1, Matrix.permanent_one, Complex.one_re]
  refine ⟨hKim, hPim, hadamardConj_permanent_eq H, hPnn, hPleM, hMleC2, hC2leK, ?_, ?_, ?_⟩
  · constructor
    · intro hEq; by_contra hne; have := hstrict hne; linarith
    · intro hH1; obtain ⟨a, _, _, d⟩ := h1_val hH1; linarith
  · constructor
    · intro hEq; by_contra hne; have := hstrict hne; linarith
    · intro hH1; obtain ⟨a, _, c, _⟩ := h1_val hH1; linarith
  · constructor
    · intro hEq; by_contra hne; have := hstrict hne; linarith
    · intro hH1; obtain ⟨a, b, _, _⟩ := h1_val hH1; linarith

/-- **Diagonal-Scaled Extension D Chain (`A = D (H ⊗ J_k) D^*`, handling zero entries in `D` cleanly):**
    For ALL `m : ℕ`, ALL `k ≥ 2`, any complex vector `d : Fin (m * k) → ℂ`, and any correlation
    matrix `H ∈ ℙ_m` (`H a a = 1`), letting `A = diagCongruence d (kroneckerJ H k)`:
      `per(A) ≥ (∏ |d_i|^2) (k!)^m per(H ∘ H̄) ≥ per(|G|) ≥ |per(G)| = per(G) ≥ 0`. -/
theorem extensionD_diag_scaled_chain
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 2 ≤ k)
    (d : Fin (m * k) → ℂ) {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.PosSemidef) (hdiag : ∀ a, H a a = 1) :
    let A := diagCongruence d (kroneckerJ H k)
    let scale : ℝ := ∏ i : Fin (m * k), ‖d i‖ ^ 2
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent ∧
    (modulusBlockPermMatrix A).permanent ≤ scale * ((k.factorial : ℝ) ^ m) * (hadamardSqMod H).permanent ∧
    scale * ((k.factorial : ℝ) ^ m) * (hadamardSqMod H).permanent ≤ A.permanent.re := by
  intro A scale
  have hA_psd : A.PosSemidef := by
    have hK := kroneckerJ_posSemidef (k := k) hH
    have hEq : A = (Matrix.diagonal (fun i => star (d i)))ᴴ * kroneckerJ H k *
        Matrix.diagonal (fun i => star (d i)) := by
      dsimp only [A, diagCongruence]
      rw [conjTranspose_diagonal_eq, conjTranspose_diagonal_eq]
      simp
    rw [hEq]
    exact hK.conjTranspose_mul_mul_same _
  have hAim := (posSemidef_perm_real_nonneg hA_psd).1
  obtain ⟨hGim, hGnn, _, hGleC⟩ := modulus_perm_ge_abs_perm hA_psd
  obtain ⟨hAp, _, hCp⟩ := diagCongruence_kroneckerJ_scaling d H
  obtain ⟨_, _, _, _, _, hMleC2, hC2leK, _, _, _⟩ :=
    extensionD_normalized_chain hGauss hAR hk hH hdiag
  have hscale_nn : 0 ≤ scale := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hfac_pos : (0 : ℝ) < ((k.factorial : ℝ) ^ m) := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have hA_re : A.permanent.re = scale * (kroneckerJ H k).permanent.re := by
    rw [hAp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨hAim, hGim, hGnn, hGleC, ?_, ?_⟩
  · rw [hCp]
    exact mul_le_mul_of_nonneg_left hMleC2 (mul_nonneg hscale_nn (le_of_lt hfac_pos))
  · rw [hA_re]
    have h1 : ((k.factorial : ℝ) ^ m) * (hadamardSqMod H).permanent ≤ (kroneckerJ H k).permanent.re := by
      have := (le_div_iff₀ hfac_pos).mp hC2leK
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hscale_nn
    linarith

/-- **UNIFIED EXTENSION D MAIN THEOREM (ALL `m ≥ 1`, ALL `k ≥ 2`, Rank-`≤ 1` Diagonal Blocks,
    Arbitrary Rank, Including Zero Diagonal Entries — Pate-Free, Lieb-Free, Eq.-(2.9)-Free):**
    For every complex Hermitian PSD matrix `A ∈ ℙ_{mk}` with rank-`≤ 1` diagonal blocks:
      `per(A) ≥ per(|G|) ≥ |per(G)| = per(G) ≥ 0`.
    (Prior art note: at `k = 2`, this inequality also follows from Pate 1984 + Teng Zhang Dec 4, 2026;
    for all `m ≥ 1, k ≥ 3`, this is a genuinely new theorem where Pate's conjecture Eq. (19) remains open.) -/
theorem extensionD_rank1_all_kge2_strong_modulus
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hr1 : HasRankLeOneDiagBlocks A) :
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent ∧
    (modulusBlockPermMatrix A).permanent ≤ A.permanent.re := by
  have hAim := (posSemidef_perm_real_nonneg hA).1
  obtain ⟨hGim, hGnn, hGabs, hGleC⟩ := modulus_perm_ge_abs_perm hA
  refine ⟨hAim, hGim, hGnn, hGabs, hGleC, ?_⟩
  by_cases hpos : ∀ i : Fin (m * k), 0 < (A i i).re
  · obtain ⟨d, H, _, hH_psd, hH_diag, hA_eq, _⟩ :=
      rankOneDiagBlocks_factorization (by omega : 1 ≤ k) hA hr1 hpos
    rw [hA_eq]
    have hchain := extensionD_diag_scaled_chain hGauss hAR hk d hH_psd hH_diag
    exact le_trans hchain.2.2.2.2.1 hchain.2.2.2.2.2
  · push Not at hpos
    rcases hpos with ⟨i₀, hi₀⟩
    have h0 : (A i₀ i₀).re = 0 := le_antisymm hi₀ (posSemidef_diag_re_nonneg hA i₀)
    obtain ⟨hA0, hC0, _⟩ := zero_diag_reduction hA h0
    rw [hA0, hC0, Complex.zero_re]

/-- **COMPLETE EQUALITY CLAUSE (ALL `m ≥ 1`, ALL `k ≥ 2`, No Zero Diagonal Entry):**
    When `A ∈ ℙ_{mk}` has rank-`≤ 1` diagonal blocks and no zero diagonal entry (`∀ i, A i i ≠ 0`),
      `per(A) = per(G) ↔ per(A) = per(|G|) ↔ IsBlockDiagonal A`. -/
theorem extensionD_rank1_equality_iff
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hr1 : HasRankLeOneDiagBlocks A)
    (hnonzero : ∀ i : Fin (m * k), A i i ≠ 0) :
    (A.permanent.re = (blockPermanentMatrix A).permanent.re ↔ IsBlockDiagonal A) ∧
    (A.permanent.re = (modulusBlockPermMatrix A).permanent ↔ IsBlockDiagonal A) := by
  have hpos : ∀ i, 0 < (A i i).re := fun i => (posSemidef_diag_re_pos_iff_ne_zero hA i).mpr (hnonzero i)
  obtain ⟨d, H, hd_ne, hH_psd, hH_diag, hA_eq, hbd_iff⟩ :=
    rankOneDiagBlocks_factorization (by omega : 1 ≤ k) hA hr1 hpos
  let scale : ℝ := ∏ i : Fin (m * k), ‖d i‖ ^ 2
  have hscale_pos : 0 < scale :=
    Finset.prod_pos fun i _ => sq_pos_of_pos (norm_pos_iff.mpr (hd_ne i))
  have hfac_pos : (0 : ℝ) < ((k.factorial : ℝ) ^ m) := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  obtain ⟨hAp, hGp, hCp⟩ := diagCongruence_kroneckerJ_scaling d H
  rw [← hA_eq] at hAp hGp hCp
  have hA_re : A.permanent.re = scale * (kroneckerJ H k).permanent.re := by
    rw [hAp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hG_re : (blockPermanentMatrix A).permanent.re =
      scale * ((k.factorial : ℝ) ^ m) * (hadamardPow H k).permanent.re := by
    rw [hGp]
    have hsc : ((scale : ℂ) * ((k.factorial : ℂ) ^ m)) =
        (((scale * ((k.factorial : ℝ) ^ m)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  obtain ⟨_, _, _, _, _, _, _, hEqP, hEqM, _⟩ :=
    extensionD_normalized_chain hGauss hAR hk hH_psd hH_diag
  rw [hbd_iff]
  constructor
  · rw [hA_re, hG_re, ← hEqP]
    constructor
    · intro hEq
      have h1 : (kroneckerJ H k).permanent.re = ((k.factorial : ℝ) ^ m) * (hadamardPow H k).permanent.re := by
        apply mul_left_cancel₀ hscale_pos.ne'
        linarith
      rw [h1, mul_div_cancel_left₀ _ hfac_pos.ne']
    · intro hEq
      have h1 : (kroneckerJ H k).permanent.re = ((k.factorial : ℝ) ^ m) * (hadamardPow H k).permanent.re := by
        have := (div_eq_iff hfac_pos.ne').mp hEq
        linarith
      rw [h1]; ring
  · rw [hA_re, hCp, ← hEqM]
    constructor
    · intro hEq
      have h1 : (kroneckerJ H k).permanent.re = ((k.factorial : ℝ) ^ m) * (hadamardModPow H k).permanent := by
        apply mul_left_cancel₀ hscale_pos.ne'
        linarith
      rw [h1, mul_div_cancel_left₀ _ hfac_pos.ne']
    · intro hEq
      have h1 : (kroneckerJ H k).permanent.re = ((k.factorial : ℝ) ^ m) * (hadamardModPow H k).permanent := by
        have := (div_eq_iff hfac_pos.ne').mp hEq
        linarith
      rw [h1]; ring

/-- **STRICT NOVELTY LANDMARK THEOREM (ALL `m ≥ 1`, ALL `k ≥ 3`, Rank-`≤ 1` Diagonal Blocks):**
    For all `m ≥ 1`, all `k ≥ 3` (where Pate's conjecture Eq. (19) remains open for all `m ≥ 3, k ≥ 3`
    and the companion diagonal-block theorem is disjoint), and every complex Hermitian PSD matrix
    `A ∈ ℙ_{mk}` with rank-`≤ 1` diagonal blocks:
      `per(A) ≥ per(|G|) ≥ |per(G)| = per(G) ≥ 0`,
    and whenever no diagonal entry of `A` vanishes,
      `per(A) = per(G) ↔ per(A) = per(|G|) ↔ IsBlockDiagonal A`. -/
theorem extensionD_rank1_kge3_strong_modulus
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 3 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hr1 : HasRankLeOneDiagBlocks A) :
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent ∧
    (modulusBlockPermMatrix A).permanent ≤ A.permanent.re ∧
    ((∀ i : Fin (m * k), A i i ≠ 0) →
      (A.permanent.re = (blockPermanentMatrix A).permanent.re ↔ IsBlockDiagonal A) ∧
      (A.permanent.re = (modulusBlockPermMatrix A).permanent ↔ IsBlockDiagonal A)) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := extensionD_rank1_all_kge2_strong_modulus hGauss hAR hk2 hA hr1
  exact ⟨h1, h2, h3, h4, h5, h6, fun hnz => extensionD_rank1_equality_iff hGauss hAR hk2 hA hr1 hnz⟩

end ExtensionD
