import XuGap.InwardBand

/-!
# A common finite part at all physical energy cutoffs

At long inverse radius only the directional Wilson coefficients are
needed for U. M and N are integrated in the same norm before any energy
cutoff or transfer test is chosen.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {x : Spatial} {u z : WeylPair} {s a d b : V} {c : ℝ}
    (C : MultipletChart Z F) (h : MovingSite F x u z s a d b)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]

include h in
theorem MovingSite.wilson (hx : x ≠ 0) (hc : 0 < c) (P : FinitePart)
    (cut : E →L[ℂ] (H →L[ℂ] H)) (U N M : WilsonWord E)
    (hw : ∀ᶠ t in atTop, cut (U.field t) = C.lineW x s a (Real.exp (-t)) c)
    (hn : ∀ t, 0 ≤ t → cut (N.field t) = C.logN x s d c (-t))
    (hm : ∀ t, 0 ≤ t → cut (M.field t) = C.logM x s a d b c (-t)) :
    C.lineW x s a 1 c = cut (U.localPart P) +
      (J.rayAct u c (cut (N.integrated P)) +
        bandAct (Z.spinBandBar c (conj z)) false (cut (M.integrated P))) := by
  have v := ((U.point P).map cut).add
    ((((N.radial P).map cut).map (J.rayAct u c)).add
      (((M.radial P).map cut).map (bandAct (Z.spinBandBar c (conj z)) false)))
  refine (P.constant _).unique (v.congr ?_)
  filter_upwards [hw,eventually_ge_atTop (0:ℝ)] with t ht h₀
  rw [ht]
  exact (h.inward_integral C hx hc cut N M hn hm h₀).symm

theorem MultipletChart.derivative_read (hc : 0 < c) (u : WeylPair) (v : V) :
    C.full (F.rightHook.direction v u (conj u)) c = J.rayAct u c (C.full v c) := by
  rw [JointSpectrum.rayAct,bandAct_translation,C.ray_action hc.le]

#print axioms XuGap.MovingSite.wilson
#print axioms XuGap.MultipletChart.derivative_read

end XuGap
