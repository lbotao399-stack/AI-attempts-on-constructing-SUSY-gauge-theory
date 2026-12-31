import ChargeLimit.AxialIdentity

/-! Symmetry and a zero theorem for the exact signed correlations.
No commutation of Grassmann letters is used to define the word. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap
namespace ChargeLimit.Finite
open Ordered
variable {N : ℕ+} {k : ℕ} {β : ℝ} {c : SU2 → ℝ}

def kernel (N : ℕ+) (U : GaugeField (N*2)) : FieldOp N :=
  onSpin chargeConj * overlap (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) (fermionLinks U)

def Axial (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : Prop :=
  ∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 → Nonempty (AuxiliaryLaw U (kernel N U))

variable (h : Axial N β c) {l : Fin k → Paper.Field} {Z : MatrixZ}
include h

lemma Axial.integral (Z : MatrixZ) (l : Fin k → Paper.Field) {x : Fin k → Lattice N}
    (hx : Function.Injective x) :
    latticeIntegral β c (letters (rotate Z) l x) = latticeIntegral β c (letters Z l x) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  change (wilsonWeight β c U : ℂ) * berezin (gaussian (kernel N U) * _) =
    _ * berezin (gaussian (kernel N U) * _)
  by_cases hu : wilsonWeight β c U = 0
  · simp [hu]
  obtain ⟨ha⟩ := h U hu
  rw [ha.rotate Z l hx]

lemma Axial.zero (he : ∀ i, EigenRow Z (l i)) (hn : (∏ j, phase (l j)) ≠ 1)
    {x : Fin k → Lattice N} (hx : Function.Injective x) :
    latticeIntegral β c (letters Z l x) = 0 := by
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun U => ?_
  change (wilsonWeight β c U : ℂ) * berezin (gaussian (kernel N U) * _) = 0
  by_cases hu : wilsonWeight β c U = 0
  · simp [hu]
  obtain ⟨ha⟩ := h U hu
  rw [ha.vanishes he hn hx,mul_zero]

theorem Axial.symmetry (Z : MatrixZ) (l : Fin k → Paper.Field) (a : ℝ)
    {f : 𝓢(Points k,ℂ)} (hf : TimeOrdered f) :
    latticeCorrelation (N:=N) a β c (rotate Z) l f = latticeCorrelation (N:=N) a β c Z l f := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f (fun j => position a (x j)) = 0
  · simp only [hx,mul_zero,zero_mul]
  change _ * (latticeIntegral β c (letters (rotate Z) l x) / _) =
    _ * (latticeIntegral β c (letters Z l x) / _)
  rw [h.integral _ _ (ordered_injective hf hx)]

theorem Axial.selection (he : ∀ i, EigenRow Z (l i)) (hn : (∏ j, phase (l j)) ≠ 1)
    (a : ℝ) {f : 𝓢(Points k,ℂ)} (hf : TimeOrdered f) :
    latticeCorrelation (N:=N) a β c Z l f = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : f (fun j => position a (x j)) = 0
  · simp only [hx,mul_zero,zero_mul]
  change _ * (latticeIntegral β c (letters Z l x) / _) = 0
  rw [h.zero he hn (ordered_injective hf hx),zero_div,mul_zero]

theorem Axial.odd_bilinears (hz : Graded Z) (hl : ∀ i, ¬ (l i).fermionic)
    (hk : Odd k) (a : ℝ) {f : 𝓢(Points k,ℂ)} (hf : TimeOrdered f) :
    latticeCorrelation (N:=N) a β c Z l f = 0 := by
  refine h.selection (fun i => bilinear_eigen hz (hl i)) ?_ a hf
  have hp (i : Fin k) : phase (l i) = -1 := by
    have hi := hl i
    cases e : l i <;> simp [phase,e,Paper.Field.fermionic] at hi ⊢
  simp only [hp,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hk.neg_one_pow]
  norm_num

end ChargeLimit.Finite
