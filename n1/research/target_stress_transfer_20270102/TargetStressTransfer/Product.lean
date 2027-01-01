import TargetStressTransfer.Graph

/-! Insert and then remove a single intermediate energy cut in the true order of a pair of fields. Only the outer factor needs graph continuity. -/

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
theorem core_fix (sp : U.SpectrumIn forwardCone) {u F : ℝ} (p : 0 < u) (l : u ≤ F)
    (v : H) : core U sp F (band U u v) = core U sp u v :=
  Subtype.ext (DFunLike.congr_fun ((windows U).right _ _ p l) v)

theorem ordered (sp : U.SpectrumIn forwardCone) {A B : Field}
    {K D : ℝ → Op} (a : Realizes U sp K A) (b : Realizes U sp D B)
    {u F : ℝ} (p : 0 < u) (l : u ≤ F) (v : H) :
    band U u (K F (D F (band U u v))) =
      band U u (A (core U sp F (B (core U sp u v))) : H) := by
  have q := p.trans_le l
  rw [a F q,b F q,core_fix U sp p l,core_fix U sp q le_rfl]
  exact DFunLike.congr_fun ((windows U).left _ _ p l) _

theorem remove_middle (sp : U.SpectrumIn forwardCone) {A B : Field}
    {K D : ℝ → Op} (a : Realizes U sp K A) (b : Realizes U sp D B)
    (g : Through U sp A) {u : ℝ} (p : 0 < u) (v : H) :
    Tendsto (fun F => band U u (K F (D F (band U u v)))) atTop
      (𝓝 (band U u (A (B (core U sp u v)) : H))) := by
  have h := ((band U u).continuous.tendsto _).comp (g (B (core U sp u v)))
  exact h.congr' (by
    filter_upwards [eventually_ge_atTop u] with F l
    exact (ordered U sp a b p l v).symm)

theorem middle (sp : U.SpectrumIn forwardCone) {A B : Field}
    {K D : ℝ → Op} (a : Realizes U sp K A) (b : Realizes U sp D B)
    (g : Through U sp A) (h : Through U sp B) {E : ℝ} (p : 0 < E)
    {Y : Op} (eq : ∀ v : H, band U (E/2) (A (B (core U sp (E/2) v)) : H) -
      band U (E/2) (B (A (core U sp (E/2) v)) : H) = Y v) :
    Weak atTop (trunc (band U) K D E) Y := by
  intro v w
  have q : 0 < E/2 := by positivity
  have t := (remove_middle U sp a b g q v).sub (remove_middle U sp b a h q v)
  rw [eq] at t
  have s : Tendsto (level E) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).const_mul_atTop p
  simp only [trunc,bracket,mul_apply_eq_comp,sub_apply,map_sub]
  exact tendsto_const_nhds.inner (t.comp s)

end
end TargetStressTransfer

#print axioms TargetStressTransfer.core_fix
#print axioms TargetStressTransfer.ordered
#print axioms TargetStressTransfer.remove_middle
#print axioms TargetStressTransfer.middle
