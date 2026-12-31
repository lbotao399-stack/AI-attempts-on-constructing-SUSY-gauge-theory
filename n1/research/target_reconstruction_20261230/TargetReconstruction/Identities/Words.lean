import TargetReconstruction.Statements.Identities

namespace TargetReconstruction.SectorIdentity
open Paper MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V} {n : ℕ}

def conjugateTest (f : Test) : Test := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

def dagger (o : Ops V) : Word V → Word V
  | [] => []
  | (v,f) :: w => dagger o w ++ [(o.star v, conjugateTest f)]

def vac (h : Wightman o T) : T.domain := ⟨T.vacuum, h.vacuum_mem⟩

def combo (T : Theory V) (c : Fin n → ℂ) (w : Fin n → Word V) (ψ : T.domain) : T.domain :=
  ∑ i, c i • T.word (w i) ψ

omit [AddCommGroup V] [Module ℂ V] in
/-- Concatenating words composes the corresponding operators. -/
theorem append_word (u w : Word V) (ψ : T.domain) :
    T.word (u ++ w) ψ = T.word u (T.word w ψ) := by
  simp [Theory.word]

/-- Reversal and conjugation give a formal adjoint on the common domain. -/
theorem adjoint_word (h : Wightman o T) (w : Word V) (ψ χ : T.domain) :
    ⟪T.word w ψ, χ⟫_ℂ = ⟪ψ, T.word (dagger o w) χ⟫_ℂ := by
  induction w generalizing χ with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    rw [dagger, append_word]
    exact (h.adjoint v f (conjugateTest f) (T.word w ψ) χ (fun _ => rfl)).trans (ih _)

/-- The formal adjoint of a sum conjugates its coefficients. -/
theorem adjoint_combo (h : Wightman o T) (c : Fin n → ℂ) (w : Fin n → Word V) (ψ χ : T.domain) :
    ⟪combo T c w ψ, χ⟫_ℂ =
      ⟪ψ, combo T (fun i => conj (c i)) (fun i => dagger o (w i)) χ⟫_ℂ := by
  simp only [combo, sum_inner, inner_sum, inner_smul_left, inner_smul_right, adjoint_word h]

/-- An identity on the whole domain also annihilates the domain after taking adjoints. -/
theorem adjoint_zero (h : Wightman o T) (c : Fin n → ℂ) (w : Fin n → Word V)
    (hz : ∀ ψ, combo T c w ψ = 0) (χ : T.domain) :
    combo T (fun i => conj (c i)) (fun i => dagger o (w i)) χ = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← adjoint_combo h, hz, inner_zero_left]

/-- Each pair of summands contributes a single vacuum expectation value. -/
theorem pair_word (h : Wightman o T) (a u w : Word V) (z t : ℂ) :
    ⟪z • T.word u (T.word a (vac h)), t • T.word w (T.word a (vac h))⟫_ℂ =
      conj z * (t * ⟪T.vacuum, T.word (dagger o (u ++ a) ++ (w ++ a)) (vac h)⟫_ℂ) := by
  rw [inner_smul_left, inner_smul_right, ← append_word, ← append_word, adjoint_word h,
    ← append_word]
  rfl

variable {S : Type} [MeasurableSpace S] {P : Measure S}

def Mean (P : Measure S) (g : S → ℂ) (z : ℂ) := Integrable g P ∧ ∫ s, g s ∂P = z

/-- Finite sums preserve integrability and the specified means. -/
theorem mean_sum {g : Fin n → S → ℂ} {z : Fin n → ℂ} (h : ∀ i, Mean P (g i) (z i)) :
    Mean P (fun s => ∑ i, g i s) (∑ i, z i) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (g i) P := fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (Finset.sum_congr rfl fun i _ => (h i).2)⟩

/-- Multiplication by a constant preserves the mean formula. -/
theorem mean_mul (c : ℂ) {g : S → ℂ} {z : ℂ} (h : Mean P g z) :
    Mean P (fun s => c * g s) (c * z) := by
  refine ⟨h.1.const_mul c, ?_⟩
  rw [integral_const_mul, h.2]

/-- A zero average of squared norms forces the vectors to vanish almost everywhere. -/
theorem ae_zero {H : S → Type} [∀ s, NormedAddCommGroup (H s)] [∀ s, InnerProductSpace ℂ (H s)]
    (v : ∀ s, H s) (h : Mean P (fun s => ⟪v s, v s⟫_ℂ) 0) :
    ∀ᵐ s ∂P, v s = 0 := by
  have hn : 0 ≤ fun s => RCLike.re ⟪v s, v s⟫_ℂ := fun s => inner_self_nonneg
  have hi := (integral_eq_zero_iff_of_nonneg hn h.1.re).mp
    ((integral_re h.1).trans (by rw [h.2, map_zero]))
  filter_upwards [hi] with s hs
  change RCLike.re ⟪v s, v s⟫_ℂ = 0 at hs
  exact (re_inner_self_nonpos (𝕜 := ℂ)).mp hs.le

/-- Averaging words transfers a vanishing combination on any fixed word vector. -/
theorem transfer (hT : Wightman o T) {F : S → Theory V} (hw : ∀ s, Wightman o (F s))
    (hp : ∀ u : Word V, Mean P (fun s => ⟪(F s).vacuum, (F s).word u (vac (hw s))⟫_ℂ)
      ⟪T.vacuum, T.word u (vac hT)⟫_ℂ)
    (c : Fin n → ℂ) (w : Fin n → Word V) (a : Word V) (hz : combo T c w (T.word a (vac hT)) = 0) :
    ∀ᵐ s ∂P, combo (F s) c w ((F s).word a (vac (hw s))) = 0 := by
  apply ae_zero (H := fun s => (F s).domain)
  have hz' := (inner_self_eq_zero (𝕜 := ℂ)).mpr hz
  rw [← hz']
  simp only [combo, sum_inner, inner_sum, pair_word hT, pair_word (hw _)]
  exact mean_sum fun j => mean_sum fun i =>
    mean_mul (conj (c i)) (mean_mul (c j) (hp (dagger o (w i ++ a) ++ (w j ++ a))))

end
end TargetReconstruction.SectorIdentity
