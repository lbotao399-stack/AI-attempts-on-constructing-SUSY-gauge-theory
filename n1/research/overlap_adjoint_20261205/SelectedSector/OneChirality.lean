import SelectedSector.OriginWard
import XuGap.ActualPresectorChargeMove

/-! The adjoint Ward identity follows by reversing the two slots.
The sign of the reflected output is negative on an even input and
positive on an odd input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}
variable {M N K : OriginalU06HeatFamily851 S}
variable {p : Bool} {Q B : Module.End ℂ S.resolution.smooth}

theorem AtOrigin.adjoint {M' N' : OriginalU06HeatFamily851 S}
    (h : AtOrigin M N p Q B)
    (hM : Match D (boundary M') (boundary M).adj)
    (hN : Match D (boundary N') ((boundary N).adj.scale (if p then 1 else -1))) :
    AtOrigin M' N' p B Q := by
  have hm (x y) : originalU06Origin851 M' x y = conj (originalU06Origin851 M y x) :=
    hM.eq x y
  have hn (x y) : originalU06Origin851 N' x y =
      (if p then (1:ℂ) else -1) * conj (originalU06Origin851 N y x) := hN.eq x y
  intro x y
  simp only [hm,hn,← h y x]
  cases p <;> simp [map_sub,map_add]
  ring

def Moves (S : JointSpectrum H) (Q : Module.End ℂ S.resolution.smooth) : Prop :=
  ∀ x v, Q (S.translate x v) = S.translate x (Q v)

omit [CompleteSpace H] in
theorem Moves.neg (h : Moves S Q) : Moves S (-Q) := by
  intro x v
  rw [LinearMap.neg_apply,h,LinearMap.neg_apply]
  exact (map_neg (S.moveCore x) _).symm

omit [CompleteSpace H] in
theorem Moves.unneg (h : Moves S (-Q)) : Moves S Q := neg_neg Q ▸ h.neg

omit [CompleteSpace H] in
theorem AtOrigin.point (h : AtOrigin M N p Q B) (hq : Moves S Q) (hb : Moves S B)
    (x : Momentum) (u v : S.resolution.smooth) :
    (if p then originalU06Read851 M x (B u) v + originalU06Read851 M x u (Q v)
      else originalU06Read851 M x (B u) v - originalU06Read851 M x u (Q v)) =
      originalU06Read851 N x u v := by
  have he := h (S.translate (-x) u) (S.translate (-x) v)
  simp only [hq _ _,hb _ _] at he
  exact he

theorem AtOrigin.smear (h : AtOrigin M N p Q B) (hq : Moves S Q) (hb : Moves S B)
    (hadj : ∀ x y, ⟪B x,y⟫_ℂ = ⟪x,Q y⟫_ℂ) (f : SpaceTest) :
    gradedDiff Q (originalU06ActualSmear851 M f) p = originalU06ActualSmear851 N f := by
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hs (A : OriginalU06HeatFamily851 S) (x y : S.resolution.smooth) :
      ⟪x,originalU06ActualSmear851 A f y⟫_ℂ = ∫ z, f z * originalU06Read851 A z x y :=
    originalU06ActualSmear_sample851 A f x y
  have hi := originalU11PointRead_integrable851 S M f (B u) v
  have hj := originalU11PointRead_integrable851 S M f u (Q v)
  cases p
  · simp only [gradedDiff,Bool.false_eq_true,if_false,oddDiff,LinearMap.sub_apply,
      Module.End.mul_apply,inner_sub_right,←hadj,hs,←integral_sub hi hj]
    apply integral_congr_ae
    filter_upwards with x
    rw [←mul_sub]
    exact congrArg (fun z => f x * z) (by simpa using h.point hq hb x u v)
  · simp only [gradedDiff,if_true,LinearMap.add_apply,Module.End.mul_apply,inner_add_right,
      ←hadj,hs,←integral_add hi hj]
    apply integral_congr_ae
    filter_upwards with x
    rw [←mul_add]
    exact congrArg (fun z => f x * z) (by simpa using h.point hq hb x u v)

#print axioms XuGap.SelectedSector.AtOrigin.adjoint
#print axioms XuGap.SelectedSector.Moves
#print axioms XuGap.SelectedSector.Moves.neg
#print axioms XuGap.SelectedSector.Moves.unneg
#print axioms XuGap.SelectedSector.AtOrigin.point
#print axioms XuGap.SelectedSector.AtOrigin.smear
end XuGap.SelectedSector
