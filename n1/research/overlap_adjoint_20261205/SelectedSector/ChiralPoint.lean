import SelectedSector.ChiralHeat

/-! Shrink the two real tests successively at fixed positive
heat time. Only a fixed bounded operator acts in the second limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}

def PairValue (F : ContinuumFields S.resolution (Bool × W)) (i : Bool × W) (ξ : ℂ) : Prop :=
  ∀ f g : OriginalRealCompactTest, (∫ x, f.val x) = 1 → (∫ x, g.val x) = 1 →
    ⟪(F.vacuum:H),ordered F i f g⟫_ℂ = ξ

theorem Primary.point_pair (hc : Chiral R.fields i) (hv : PairValue R.fields i ξ)
    {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (x y : Momentum) :
    ⟪(R.Ω:H),S.transport x ((R.M i).matrix t)
      (originalU06HeatOp851 S r (S.transport y ((R.M i).matrix t) R.Ω))⟫_ℂ = ξ := by
  let M := R.M i
  let E := originalU06HeatOp851 S r
  let X := S.transport x (M.matrix t)
  have a (g : OriginalRealCompactTest) (hg : (∫ z, g.val z) = 1) :
      ⟪(R.Ω:H),X (E (hot M t g.val R.Ω))⟫_ℂ = ξ := by
    apply tendsto_nhds_unique ((tendsto_const_nhds (x:=(R.Ω:H))).inner
      (𝕜:=ℂ) (hot_position M t x (E (hot M t g.val R.Ω))))
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
    exact ((R.hot_pair hc ht hr _ g).trans (hv _ g (probe_mass _ _) hg)).symm
  have h := (X.continuous.tendsto _).comp
    ((E.continuous.tendsto _).comp (hot_position M t y R.Ω))
  apply tendsto_nhds_unique ((tendsto_const_nhds (x:=(R.Ω:H))).inner (𝕜:=ℂ) h)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
    (a _ (probe_mass y (shortBump zero_lt_one k))).symm)

#print axioms XuGap.SelectedSector.PairValue
#print axioms XuGap.SelectedSector.Primary.point_pair
end XuGap.SelectedSector
