import ActiveLaw.Density

/-! Complete the same affine squares once more with the full inverse, solely for evaluation of the total mass. The local law and its ordered terms are unchanged. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}
open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
open WindowLog (energy mean linear Inactive)
variable {I R : Type} [Fintype R] (W : Windows I G) (Y : Rows G R)
    {O : ActualPhysicalWindowResidual851.NativeWindowRoster G}
open ActualPhysicalWindowResidual851
open WindowLog (quadratic_sum row_ratio)
variable {w : G → ℝ}

theorem inverse_completion (p : A.PosDef) {i : G} (h : Split A i 1) : Split A⁻¹ i 1 := by
  have b (j : G) : A i j = (1 : Matrix G G ℝ) i j := by rw [(h j).1,one_mul]
  have e (j : G) := WindowLog.inverse_row p b (le_refl 0) j
  intro j
  rw [WindowLog.reflect p.inv.1 i j]
  have d : A⁻¹ i j = (1:ℝ)*(1 : Matrix G G ℝ) i j := by simpa using! e j
  exact ⟨d,d⟩

def minimizer (W : Windows I G) (Y : Rows G R) :=
  -((fullSelectedGram W Y)⁻¹ *ᵥ fullSelectedSource W Y)

variable (p : (fullSelectedGram W Y).PosDef)

include p in
theorem inactive_minimum {i : G} (hi : i ∉ W.active) :
    minimizer W Y i = 0 ∧ Split (fullSelectedGram W Y)⁻¹ i 1 := by
  have a : Split (fullSelectedGram W Y) i 1 := by
    apply WindowLog.original p
    intro j
    simp [fullSelectedGram,Windows.coeff,hi,Matrix.one_apply]
  have b := inverse_completion p a
  exact ⟨by simp [minimizer,b.apply,fullSelectedSource,Windows.coeff,hi],b⟩

include p in
theorem critical :
    fullSelectedGram W Y *ᵥ minimizer W Y + fullSelectedSource W Y = 0 := by
  rw [minimizer,Matrix.mulVec_neg,Matrix.mulVec_mulVec,WindowJets.inverse_right p,
    Matrix.one_mulVec,neg_add_cancel]

include p in
theorem constant_tilt (g : ℝ) :
    tilt W Y (fullSelectedGram W Y)⁻¹ (minimizer W Y) g =
      fun _ => ENNReal.ofReal (Real.exp (-energy W Y (minimizer W Y)/g^2)) := by
  funext z
  simp [tilt,exponent,linear,critical W Y p,WindowJets.inverse_right p]

include p in
theorem exact_law (hg : 0 < g) :
    Law W Y (fullSelectedGram W Y)⁻¹ (minimizer W Y) g := by
  have e (i : G) (hi : i ∉ W.active) := inactive_minimum W Y p hi
  exact law W Y (by simp [WindowJets.inverse_right p]) (fun i hi => (e i hi).1)
    (fun i hi => (e i hi).2) p.inv hg

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.inverse_completion
#print axioms XuGap.ActiveLaw.minimizer
#print axioms XuGap.ActiveLaw.inactive_minimum
#print axioms XuGap.ActiveLaw.critical
#print axioms XuGap.ActiveLaw.constant_tilt
#print axioms XuGap.ActiveLaw.exact_law
