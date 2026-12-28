import XuGap.TranslationLimit

/-!
# From the weak Ward limit on bounded bands to equality on the smooth core
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable (U : SpinStress V) {κ : ℝ} {l : ℂ}
variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} {P : PointParity R}
variable {U} {a : ι} {g : SpaceTest} {r t : ℝ}
variable (P) (w : StressNormalization C U)
    (hg : HasCompactSupport (⇑g : Momentum → ℂ)) (hk : tsupport g ⊆ localCone r)
    (hr : r < t) (ht : 1 ≤ t)


include P w hg hk hr ht in
theorem StressNormalization.stable (a : ι) (j : HookIdx) {b : ℝ} (hb : t ≤ b) :
    C.measuredStress U a g j t = C.measuredStress U a g j b :=
  (w.raised P a g hg).wall_constant ht hr hk hb j

include P w hg hk hr ht in
theorem StressNormalization.on_cuts (a : ι) (j : HookIdx) (d : ℝ) (hd : 0 ≤ d) (x y : H) :
    ⟪(J.input d).includeBand x,C.measuredStress U a g j t ((J.input d).includeBand y)⟫_ℂ =
    ⟪(J.input d).includeBand x,probeWord (Z.fields.smear a g).act (Z.fields.raisedP j)
      ((J.input d).includeBand y)⟫_ℂ := by
  apply tendsto_nhds_unique _ (w.charge a g hg j d hd x y)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
  rw [w.stable P hg hk hr ht a j hn]

include P w hg hk hr ht in
theorem StressNormalization.exact_charge (a : ι) (j : HookIdx) :
    C.measuredStress U a g j t =
      probeWord (Z.fields.smear a g).act (Z.fields.raisedP j) := by
  obtain ⟨A,ha⟩ := C.measured_back (U := U) a g j ht
  obtain ⟨B,hb⟩ := (show CoreAdjoint _ _ from
    (Z.fields.smear a g).formal).probe (Z.raised_adjoint j)
  exact J.core_from_bands ha hb (w.on_cuts P hg hk hr ht a j)

#print axioms XuGap.StressNormalization.stable
#print axioms XuGap.StressNormalization.on_cuts
#print axioms XuGap.StressNormalization.exact_charge

end XuGap
