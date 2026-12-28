import XuGap.OddSample
import XuGap.ApartRegions

/-!
# Graded locality before and after removing the spatial test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (X : ContinuumSector S L ι) (e : GapScale) {r : ℝ}
    (b : ContDiffBump (0:Spatial)) (u : ShortSeed r) (i : ι)

theorem ContinuumSector.smear_back {f : SpaceTest} (hc : HasCompactSupport ⇑f)
    (hf : ∀ x, conj (f x) = f x) (v : S.resolution.smooth) :
    (X.fields.smear i f).back v = (X.fields.smear (X.fields.conjugate i) f).act v := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro w
  rw [inner_sub_right,sub_eq_zero,← (X.fields.smear i f).formal,← inner_conj_symm,
    X.fields.sample i f hc,X.fields.sample _ f hc,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,hf,X.fields.adjoint]
  rfl

theorem ContinuumSector.odd_pair {i j : ι} (hi : X.fields.parity i = true)
    (hj : X.fields.parity j = true)
    {f g : SpaceTest} (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (rf : ∀ x, conj (f x) = f x) (rg : ∀ x, conj (g x) = g x)
    (h : apart (tsupport f) (tsupport g)) (v : S.resolution.smooth) :
    ⟪((X.fields.smear i f).act v : H),((X.fields.smear j g).act v : H)⟫_ℂ +
    ⟪((X.fields.smear (X.fields.conjugate j) g).act v : H),
      ((X.fields.smear (X.fields.conjugate i) f).act v : H)⟫_ℂ = 0 := by
  have hloc := X.fields.localPair (X.fields.conjugate i) j f g hf hg h
  simp only [X.fields.same,hi,hj,Bool.and_self,if_true] at hloc
  rw [(X.fields.smear i f).formal,X.smear_back i hf rf,
    (X.fields.smear (X.fields.conjugate j) g).formal,X.smear_back _ hg rg,
    X.fields.involutive,← Module.End.mul_apply,hloc,LinearMap.neg_apply,
    Submodule.coe_neg,inner_neg_right,Module.End.mul_apply,neg_add_cancel]

omit [CompleteSpace H] in
theorem ContinuumSector.low_translate (x : Momentum) (v : H) :
    S.translate x (S.lowInput e (S.move (-x) v)) = S.lowInput e v := by
  apply Subtype.ext
  change S.move x (S.cut e (S.move (-x) v)) = S.cut e v
  have h : Commute (S.move x) (S.cut e) := S.U_cut _ _
  rw [← ContinuousLinearMap.mul_apply,h.eq,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply (S.move x) (S.move (-x)),← S.move_add,add_neg_cancel,S.move_zero,
    ContinuousLinearMap.one_apply]

theorem ContinuumSector.odd_translate {x : Momentum} {f g : SpaceTest}
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (he : ∀ y, g (y+x) = f y) (v : H) :
    ((X.fields.smear i g).act (S.lowInput e v) : H) =
    S.move x ((X.fields.smear i f).act (S.lowInput e (S.move (-x) v))) := by
  have h := X.smear_shift x i f g hf hg he (S.lowInput e (S.move (-x) v))
  rw [ContinuumSector.low_translate e] at h
  exact congrArg Subtype.val h

#print axioms XuGap.ContinuumSector.smear_back
#print axioms XuGap.ContinuumSector.odd_pair
#print axioms XuGap.ContinuumSector.low_translate
#print axioms XuGap.ContinuumSector.odd_translate

end XuGap
