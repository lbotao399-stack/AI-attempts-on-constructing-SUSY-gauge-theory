import SelectedSector.Crossed
import XuGap.ActualPresectorPointCovariance
import XuGap.ActualFZFromCommonClasses

/-! Literal real compact smears and the unshifted point label.
Only the original dotted action on the indicated label is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]

def single (F : ContinuumFields S.resolution ι) (i : ι) (f : OriginalRealCompactTest) : H :=
  (F.smear i f.val).act F.vacuum

def ordered (F : ContinuumFields S.resolution ι) (i : ι)
    (f g : OriginalRealCompactTest) : H :=
  (F.smear i f.val).act ((F.smear i g.val).act F.vacuum)

def point (F : ContinuumFields S.resolution ι) (i : ι) : ℂ :=
  (F.form i).read 0 F.vacuum F.vacuum

theorem smear_ground (ht : Translates S F) (i : ι) (f : OriginalRealCompactTest)
    (hm : (∫ x, f.val x) = 1) {u v : S.resolution.smooth}
    (hu : S.cut 0 u = u) (hv : S.cut 0 v = v) :
    ⟪(u:H),((F.smear i f.val).act v:H)⟫_ℂ = (F.form i).read 0 u v := by
  have he (x : Momentum) : (F.form i).read x u v = (F.form i).read 0 u v := by
    have h := actualPresectorPoint_translate F ht i 0 x u v
    have h₁ : S.translate x u = u := Subtype.ext (S.fixed_of_ground hu _)
    have h₂ : S.translate x v = v := Subtype.ext (S.fixed_of_ground hv _)
    simpa only [zero_add,h₁,h₂] using h
  have hs := F.sample i f.val f.property.1 u v
  simp_rw [he] at hs
  rw [integral_mul_const,hm,one_mul] at hs
  exact hs

theorem smear_point (ht : Translates S F) (hΩ : S.cut 0 F.vacuum = F.vacuum)
    (i : ι) (f : OriginalRealCompactTest) (hm : (∫ x, f.val x) = 1) :
    ⟪(F.vacuum:H),single F i f⟫_ℂ = point F i :=
  smear_ground ht i f hm hΩ hΩ

theorem smear_cut (ht : Translates S F) (i : ι) (f g : OriginalRealCompactTest)
    (hf : (∫ x, f.val x) = 1) (hg : (∫ x, g.val x) = 1)
    {v : S.resolution.smooth} (hv : S.cut 0 v = v) :
    S.cut 0 ((F.smear i f.val).act v) = S.cut 0 ((F.smear i g.val).act v) := by
  apply ext_inner_left ℂ
  intro x
  let u := (S.input 0).includeBand x
  have hu : S.cut 0 u = u := (S.cut_band 0).idem x
  rw [←(S.cut_band 0).hermitian,←(S.cut_band 0).hermitian]
  exact (smear_ground ht i f hf hu hv).trans (smear_ground ht i g hg hu hv).symm

def Chiral (F : ContinuumFields S.resolution ι) (i : ι) : Prop :=
  ∀ f : OriginalRealCompactTest, Closed F (F.smear i f.val)

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {B : ContinuumFields S.resolution (Bool × W)}

theorem chiral_label (K : ActualOperators8Labels B)
    (R : OriginalRealCompactTest → Bool → W →ₗ[ℂ] Module.End ℂ S.resolution.smooth)
    (read : ∀ f p w, R f p w = (B.smear (p,w) f.val).act)
    (bar : Fin 2 → Module.End ℂ W) (s : W)
    (hb : ∀ j w, K.barLabel j (false,w) = (true,bar j w))
    (hp : B.parity (false,s) = false) (hc : ∀ j, bar j s = 0) :
    Chiral B (false,s) := by
  intro f j x
  have h := (actualEvenOriginalBar B K j (false,s) hp f).trans
    (actualCommonFZ_chiralRead B K R read bar hb s hc f j)
  rw [gradedAction_even,sub_eq_zero] at h
  exact LinearMap.congr_fun h x

#print axioms XuGap.SelectedSector.single
#print axioms XuGap.SelectedSector.ordered
#print axioms XuGap.SelectedSector.point
#print axioms XuGap.SelectedSector.smear_ground
#print axioms XuGap.SelectedSector.smear_point
#print axioms XuGap.SelectedSector.smear_cut
#print axioms XuGap.SelectedSector.Chiral
#print axioms XuGap.SelectedSector.chiral_label
end XuGap.SelectedSector
