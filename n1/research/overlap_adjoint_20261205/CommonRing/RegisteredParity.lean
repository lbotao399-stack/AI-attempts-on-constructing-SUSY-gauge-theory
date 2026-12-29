import CommonRing.OriginLinear
import CommonRing.RegistryWard
import XuGap.ActualCommonParityProject

/-! The supplied central group element induces the two complementary physical label projections. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 2200000
set_option maxRecDepth 5400

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {G : ActualRNU18Registry J W Λ} (L : MatrixLabels G.sector)
    (tag : ∀ i, G.F.parity i = i.1)

include tag in
theorem central_sign (f : OriginalRealCompactTest) (p : Bool) (w : W) :
    L.smear f p (G.a G.z w) = if p then -(L.smear f p w) else L.smear f p w := by
  have a := G.hBare.centralSmear (p,w) f.val f.property.1
  have t : G.sector.fields.parity (p,w) = p := tag _
  change L.smear f p (G.a G.z w) =
    if G.sector.fields.parity (p,w) then -(L.smear f p w) else L.smear f p w at a
  rwa [t] at a

include tag L in
theorem central_involution : G.a G.z * G.a G.z = 1 := by
  apply LinearMap.ext
  intro w
  apply sub_eq_zero.mp
  apply L.injective
  intro f p
  rw [map_sub,Module.End.mul_apply,Module.End.one_apply,central_sign L tag,central_sign L tag]
  cases p <;> simp

include tag in
theorem central_project (p t : Bool) (w : W) (f : OriginalRealCompactTest) :
    L.smear f t (actualCommonParityProject (G.a G.z) p w) =
      if p = t then L.smear f t w else 0 := by
  simp only [actualCommonParityProject,LinearMap.smul_apply,LinearMap.add_apply,
    Module.End.one_apply,map_smul,map_add,central_sign L tag]
  cases p <;> cases t <;> simp <;> module

include tag in
theorem even_column (w : W) :
    ∃ u : W, ∀ f, L.smear f false u = L.smear f false w ∧ L.smear f true u = 0 := by
  refine ⟨actualCommonParityProject (G.a G.z) false w,fun f => ?_⟩
  simp [central_project L tag]

include tag in
theorem fixed_odd_zero (w : W) (h : G.a G.z w = w) (f : OriginalRealCompactTest) :
    L.smear f true w = 0 := by
  simpa only [actualCommonParityProject_even _ h,Bool.false_eq_true,if_false] using
    central_project L tag false true w f

#print axioms XuGap.NativeSchwartz.central_sign
#print axioms XuGap.NativeSchwartz.central_involution
#print axioms XuGap.NativeSchwartz.central_project
#print axioms XuGap.NativeSchwartz.even_column
#print axioms XuGap.NativeSchwartz.fixed_odd_zero
end XuGap.NativeSchwartz
