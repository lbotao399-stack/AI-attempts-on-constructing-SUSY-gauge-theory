import PairedWords.CentreLimit
import PairedWords.ExactNotes

/-! Comparison at fixed retained levels implies the existing ordered leaf, even for bounded moving coefficients. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open TwistedVacuum

variable {W : Fin k → Word}

theorem AtPeriod.forms (c : AtPeriod D i μ) (h : Conventions D)
    (hz : ScalarContinuous D i D.G) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) (B : ℝ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N in atTop, ∀ a : Fin k → ℂ, price a ≤ B →
      CloseForm (actualMatrix D i N μ W) a η := by
  let ε := η / (|B| + 1)
  have ep : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [c.distance h hz hd hw ep] with N hN a ha
  obtain ⟨P,hp,hM⟩ := hN
  obtain ⟨t,ht,h1⟩ := near_gram a hM hp
  refine ⟨t,ht,h1.trans ?_⟩
  rw [show ε = η / (|B| + 1) from rfl,mul_div_assoc',
    div_le_iff₀ (show 0 < |B| + 1 by positivity),mul_comm η]
  exact mul_le_mul_of_nonneg_right (ha.trans ((le_abs_self B).trans (by linarith))) he.le

def LargePeriods (D : Notes tr) : Prop := ∀ᶠ i in atTop, ∀ μ, AtPeriod D i μ

theorem reflection (h : Conventions D) (hz : ∀ᶠ i in atTop, ScalarContinuous D i D.G)
    (hc : LargePeriods D) : ReflectionPositiveO D := by
  filter_upwards [hz,hc] with i hi ci μ δ hd k W hw a η he
  filter_upwards [(ci μ).forms (W := W) h hi hd hw (price a) he] with N hN
  exact hN a le_rfl

theorem exact_reflection (h : Conventions D) (hc : LargePeriods (exactNotes D)) :
    ReflectionPositiveO (exactNotes D) :=
  reflection (exact_conventions h) (Eventually.of_forall (fun i => exact_continuous D i _)) hc

#print axioms PairedWords.AtPeriod.forms
#print axioms PairedWords.LargePeriods
#print axioms PairedWords.reflection
#print axioms PairedWords.exact_reflection

end PairedWords
end
