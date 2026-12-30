import SelectedSector.Smear
import XuGap.ActualCommonGraphCorner

/-! Ground compression of the original label is independent of the
unit-mass smear. On a chiral product the intermediate corner is exact. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]

def corner (F : ContinuumFields S.resolution ι) (i : ι) (f : OriginalRealCompactTest) :
    H →L[ℂ] H :=
  actualGroundWordCorner F [(⟨i,f.val,f.property.1⟩ : ActualGroundAtom F).field]

theorem corner_apply (i : ι) (f : OriginalRealCompactTest) (u : H) :
    corner F i f u = S.cut 0 ((F.smear i f.val).act ((S.input 0).includeBand u)) := rfl

theorem corner_vacuum (hΩ : S.cut 0 F.vacuum = F.vacuum)
    (i : ι) (f : OriginalRealCompactTest) :
    corner F i f F.vacuum = S.cut 0 (single F i f) := by
  rw [corner_apply,show (S.input 0).includeBand (F.vacuum:H) = F.vacuum from Subtype.ext hΩ]
  rfl

theorem corner_ground (i : ι) (f : OriginalRealCompactTest) (x : H) :
    S.cut 0 (corner F i f x) = corner F i f x := actualGroundWordCorner_left F _ x

theorem corner_independent (ht : Translates S F) (i : ι) (f g : OriginalRealCompactTest)
    (hf : (∫ x, f.val x) = 1) (hg : (∫ x, g.val x) = 1) :
    corner F i f = corner F i g := by
  apply ContinuousLinearMap.ext
  intro x
  exact smear_cut ht i f g hf hg (v:=(S.input 0).includeBand x) ((S.cut_band 0).idem x)

theorem Common.central (C : Common S F Λ) (i : ι) (f : OriginalRealCompactTest)
    (A : Set Λ) (hA : MeasurableSet A) : Commute (C.p A) (corner F i f) :=
  actualCommonGraph_corner F C.total C.ground (actualCommonGraph_atomCovariant C.move)
    (C.p A) (C.P.graph A hA) _

theorem Chiral.product (g₀ : IsTranslationGenerator S 0 (F.susy.P 0))
    (hΩ : S.cut 0 F.vacuum = F.vacuum) {i : ι} (h : Chiral F i)
    (f g : OriginalRealCompactTest) :
    S.cut 0 (ordered F i f g) = corner F i f (corner F i g F.vacuum) := by
  rw [corner_vacuum hΩ,corner_apply]
  apply ext_inner_left ℂ
  intro x
  let u := (S.input 0).includeBand x
  have hu : S.cut 0 u = u := (S.cut_band 0).idem x
  rw [←(S.cut_band 0).hermitian,←(S.cut_band 0).hermitian]
  let y := (S.input 0).includeBand (S.cut 0 (single F i g))
  have hy : (y:H) = S.cut 0 (single F i g) := (S.cut_band 0).idem _
  refine ((h f).insert g₀ (h g) hu hΩ).trans ?_
  exact (congrArg (fun v => ⟪((F.smear i f.val).back u:H),v⟫_ℂ) hy.symm).trans
    ((F.smear i f.val).reverse.formal u y)

theorem Chiral.square (g₀ : IsTranslationGenerator S 0 (F.susy.P 0))
    (hΩ : S.cut 0 F.vacuum = F.vacuum) (ht : Translates S F)
    {i : ι} (h : Chiral F i) (a f g : OriginalRealCompactTest)
    (ha : (∫ x, a.val x) = 1) (hf : (∫ x, f.val x) = 1) (hg : (∫ x, g.val x) = 1) :
    S.cut 0 (ordered F i f g) = corner F i a (corner F i a F.vacuum) := by
  rw [h.product g₀ hΩ,corner_independent ht i f a hf ha,corner_independent ht i g a hg ha]

#print axioms XuGap.SelectedSector.corner
#print axioms XuGap.SelectedSector.corner_apply
#print axioms XuGap.SelectedSector.corner_vacuum
#print axioms XuGap.SelectedSector.corner_ground
#print axioms XuGap.SelectedSector.corner_independent
#print axioms XuGap.SelectedSector.Common.central
#print axioms XuGap.SelectedSector.Chiral.product
#print axioms XuGap.SelectedSector.Chiral.square
end XuGap.SelectedSector
