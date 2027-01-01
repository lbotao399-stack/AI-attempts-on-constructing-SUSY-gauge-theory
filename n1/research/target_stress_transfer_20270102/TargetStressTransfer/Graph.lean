import TargetStressTransfer.Native

/-! Apply the differentiation argument of GoT.Lib.Energy.P_act to the sharp projector, then remove the cut in every energy graph norm. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
theorem momentum_core (sp : U.SpectrumIn forwardCone) (E : ℝ) (μ : Fin 4) (v : U.smooth) :
    U.P μ (core U sp E v) = core U sp E (U.P μ v) := by
  have d (x : E4) : (U.gen x (core U sp E v) : H) = band U E (U.gen x v : H) := by
    have t := ((band U E).restrictScalars ℝ).hasFDerivAt.comp (0 : E4) (Energy.gen_hasFDerivAt U v)
    have s := Energy.gen_hasFDerivAt U (core U sp E v)
    have e : (fun y => U.trans y (core U sp E v : H)) =
        (fun y => band U E (U.trans y v)) := funext fun y => (translated_band U E v y).symm
    rw [e] at s
    change fderiv ℝ (fun y => U.trans y (core U sp E v : H)) 0 x = _
    rw [e]
    exact congrArg (fun D : E4 →L[ℝ] H => D x) (s.unique t)
  apply Subtype.ext
  change _ • (U.gen _ (core U sp E v) : H) = band U E (_ • (U.gen _ v : H))
  rw [d,map_smul]

theorem power_core (sp : U.SpectrumIn forwardCone) (E : ℝ) (k : ℕ) (v : U.smooth) :
    U.energy k (core U sp E v) = core U sp E (U.energy k v) := by
  induction k with
  | zero => simp [energy]
  | succ k ih =>
    have next (w : U.smooth) : U.energy (k+1) w = U.energy k w + U.P 0 (U.energy k w) := by
      simp only [energy,pow_succ',Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply]
    rw [next,next,ih,momentum_core]
    exact Subtype.ext (map_add (band U E) _ _).symm

def Through (sp : U.SpectrumIn forwardCone) (A : Field) : Prop :=
  ∀ v : U.smooth, Tendsto (fun E : ℝ => (A (core U sp E v) : H)) atTop (𝓝 (A v : H))

theorem graph (sp : U.SpectrumIn forwardCone)
    {φ : GoT.Test → Field} (h : Recon.Bounded U φ) (f : GoT.Test) : Through U sp (φ f) := by
  intro v
  obtain ⟨N,hN⟩ := h.bound
  obtain ⟨C,S,g⟩ := hN 0
  let c := C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f
  have a (w : U.smooth) : ‖(φ f w : H)‖ ≤ c * ‖(U.energy N w : H)‖ := by
    simpa only [energy,pow_zero,Module.End.one_apply,zero_add] using g f w
  have z := (tendsto_iff_norm_sub_tendsto_zero.mp (band_strong U sp (U.energy N v))).const_mul c
  rw [mul_zero] at z
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun E => ?_) z
  have b := a (core U sp E v-v)
  rw [map_sub,map_sub,power_core] at b
  exact b

end
end TargetStressTransfer

#print axioms TargetStressTransfer.momentum_core
#print axioms TargetStressTransfer.power_core
#print axioms TargetStressTransfer.Through
#print axioms TargetStressTransfer.graph
