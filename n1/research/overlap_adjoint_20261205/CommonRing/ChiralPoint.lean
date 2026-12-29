import CommonRing.ChiralSymbol
import XuGap.SliceReading

/-! Remove the two smears on smooth vectors, one at a time. A point field need never act on the vacuum without regularization. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2400000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F) {s : V} (sc : PointScalar F s)
local notation "Ω" => Z.fields.vacuum
local notation "D" => J.resolution.smooth
local notation "A" => Z.fields.form (C.label false s)
local notation "X" => Z.fields.smear (C.label false s)

theorem point_of_compact (i : ι) (u w : D) (z : ℂ)
    (h : ∀ f : SpaceTest, HasCompactSupport (⇑f : Momentum → ℂ) →
      ⟪(u:H),((Z.fields.smear i f).act w:H)⟫_ℂ = (∫ x, f x) * z) :
    (Z.fields.form i).read 0 u w = z := by
  have hl : OriginValue (fun f => ⟪(u:H),((Z.fields.smear i f).act w:H)⟫_ℂ)
      ((Z.fields.form i).read 0 u w) :=
    ⟨fun x => (Z.fields.form i).read x u w,(Z.fields.form i).continuous _ _,rfl,
      fun f hf => (Z.fields.sample i f hf u w).symm⟩
  have hr : OriginValue (fun f => (∫ x, f x) * z) z :=
    ⟨fun _ => z,continuous_const,rfl,fun _ _ => integral_mul_const _ _⟩
  exact hl.eq hr h

include sc in
theorem chiral_origin_pair (B R : H → D)
    {b c : FourMomentum → ℂ} (hb : BoundedSymbol b) (hc : BoundedSymbol c)
    (hb0 : b 0 = 1) (hc0 : c 0 = 1)
    (hB : ∀ u, (B u:H) = J.read b u) (hR : ∀ u, (R u:H) = J.read c u)
    (w : H) (hw : ∀ u : H, ⟪u,w⟫_ℂ = (A).read 0 (R u) Ω) :
    (A).read 0 Ω (B w) = (C.mean s)^2 := by
  apply point_of_compact (Z := Z)
  intro f hf
  let u := ((X) f).back Ω
  let U := ContinuousLinearMap.adjoint (J.read b) (u:H)
  have ha : ⟪(u:H),(B w:H)⟫_ℂ = ⟪(Ω:H),(((X) f).act (B w):H)⟫_ℂ :=
    ((X) f).reverse.formal Ω (B w)
  rw [← ha,hB,← ContinuousLinearMap.adjoint_inner_left,hw]
  apply point_of_compact (Z := Z)
  intro g hg
  change ⟪(R U:H),(((X) g).act Ω:H)⟫_ℂ = _
  rw [hR,J.starLaw hc]
  change ⟪ContinuousLinearMap.adjoint (J.read b) (u:H),_⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.mul_apply,
    ← J.mul hb hc.conjugate]
  have h := chiral_symbol Z ((X) f) ((X) g) (chiral_smear_closed C sc f hf)
    (chiral_smear_closed C sc g hg) (hb.product hc.conjugate)
  rw [hb0,hc0,star_one,one_mul,one_mul,chiral_smear_mean C sc f hf,chiral_smear_mean C sc g hg] at h
  exact h.trans (by ring)

#print axioms XuGap.NativeSchwartz.point_of_compact
#print axioms XuGap.NativeSchwartz.chiral_origin_pair
end XuGap.NativeSchwartz
