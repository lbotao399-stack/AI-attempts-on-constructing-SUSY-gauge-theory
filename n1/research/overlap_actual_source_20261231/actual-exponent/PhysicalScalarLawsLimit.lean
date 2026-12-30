import PhysicalExponentReceiver

/-! Actual finite D diagonal and reflection laws pass to the SAME selected
scalar limit. This closes the algebraic/limit receiver for product words; the
finite physical D laws themselves are still source obligations. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Exponent
open Filter
open scoped Topology
variable {L : Type} {grade : L → Bool} {D Z Zbar : Coeff L}

/-- If the finite actual change coefficient vanishes on a word at every
cutoff/period, its common scalar limit vanishes there, in the correct order. -/
theorem TwoStageScalarLimits.limitD_zero_at (s : TwoStageScalarLimits grade D Z Zbar)
    (w : List L) (h : ∀ p n,(s.cutoff p n).delta w=0) : D w=0 := by
  have hp (p : ℕ) : s.perD p w=0 := by
    have ht := s.dcut p w
    rw [show (fun n => (s.cutoff p n).delta w) = (fun _ : ℕ => (0:ℂ)) from funext (h p)] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have ht := s.dvol w
  rw [show (fun p => s.perD p w) = (fun _ : ℕ => (0:ℂ)) from funext hp] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Anti-linear physical reflection is a finite coefficient identity; its
common two-stage limit uses continuity of ordinary complex conjugation. -/
theorem TwoStageScalarLimits.limitD_reflect (s : TwoStageScalarLimits grade D Z Zbar)
    (r : L → L) (h : ∀ p n,Reflects r (s.cutoff p n).delta) : Reflects r D := by
  open Step17Prep.Subset in
  intro w
  have hp (p : ℕ) : s.perD p (reflectList r w) = star (s.perD p w) := by
    have hh := s.dcut p (reflectList r w)
    rw [show (fun n => (s.cutoff p n).delta (reflectList r w)) =
        (fun n => star ((s.cutoff p n).delta w)) from funext (fun n => h p n w)] at hh
    exact tendsto_nhds_unique hh ((s.dcut p w).star)
  have hh := s.dvol (reflectList r w)
  rw [show (fun p => s.perD p (reflectList r w)) = (fun p => star (s.perD p w)) from funext hp] at hh
  exact tendsto_nhds_unique hh ((s.dvol w).star)

#print axioms TwoStageScalarLimits.limitD_zero_at
#print axioms TwoStageScalarLimits.limitD_reflect
end Step17Prep.Exponent

namespace Step17Prep.Product
open Step18.Canonical Step17Prep.Exponent YM.Analysis

/-- Actual finite no-cross support makes its limiting exponent diagonal on
product profiles. No factorization of integrated sources is assumed. -/
theorem limitD_diagonal (S S' : Hierarchy) (D : Coeff Letter)
    (s : TwoStageScalarLimits grade D (wordEval S) (wordEval S'))
    (h : ∀ p n,DiagonalExponent (s.cutoff p n).delta) : DiagonalExponent D := by
  intro p q hp hq hsep
  exact s.limitD_zero_at (p++q) (fun d n => h d n p q hp hq hsep)

/-- Final exact product-profile consumer with finite physical scalar laws:
D-even, empty coefficient, D diagonal and D reflection are now all inherited
from the same actual finite coefficient record and its two limits. Still
requires physical source implementation of that record and its analytic
limits, and old canonical PSD. -/
theorem actualExp_PSD_from_finite_laws (S S' : Hierarchy) (axis : Fin 4) (u : ℝ) (D : Coeff Letter)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (s : TwoStageScalarLimits grade D (wordEval S) (wordEval S'))
    (hdiag : ∀ p n,DiagonalExponent (s.cutoff p n).delta)
    (hreflection : ∀ p n,Reflects (reflectLetter axis u) (s.cutoff p n).delta) :
    NNKernel (fun w v : Half axis u =>
      halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w) (toHalf v)) :=
  actualExp_PSD_from_limits S S' axis u D hpos s (limitD_diagonal S S' D s hdiag)
    (s.limitD_reflect (reflectLetter axis u) hreflection)

#print axioms limitD_diagonal
#print axioms actualExp_PSD_from_finite_laws
end Step17Prep.Product
