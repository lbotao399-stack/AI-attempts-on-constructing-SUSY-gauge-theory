import XuGap.ActualOriginalRowModelFromRaw
import XuGap.ActualShiftCoreAlgebra

noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : JointSpectrum H)

omit [CompleteSpace H] in
theorem actualOriginalSmoothCut_move (E : ℝ) (y : Momentum) (v : H) :
    originalSmoothCut S E (S.move y v) =
      S.translate y (originalSmoothCut S E v) := by
  apply Subtype.ext
  change S.cut E (S.U (splitPosition y) v)=S.U (splitPosition y) (S.cut E v)
  exact DFunLike.congr_fun (S.U_cut (splitPosition y) E).eq.symm v

omit [CompleteSpace H] in
theorem actualRawWindowCore_move (E : ℝ) (k : ℕ) (y : Momentum) (v : H) :
    actualRawWindowCore S E k (S.move y v) =
      S.translate y (actualRawWindowCore S E k v) := by
  unfold actualRawWindowCore
  by_cases hk:k=0
  · simp only [hk,if_true,sub_zero]
    exact actualOriginalSmoothCut_move S _ y v
  · simp only [hk,if_false,LinearMap.sub_apply,actualOriginalSmoothCut_move]
    exact (map_sub (S.moveCore y) _ _).symm

omit [CompleteSpace H] in
theorem actualEnergyWindow_move (E : ℝ) (hE : 0≤E) (j : ℕ) (y : Momentum) (v : H) :
    actualEnergyWindow S E j (S.move y v)=S.move y (actualEnergyWindow S E j v) := by
  rw [actualEnergyWindow_eq S E hE j]
  have h (a : ℝ) : S.cut a (S.move y v)=S.move y (S.cut a v) :=
    DFunLike.congr_fun (S.U_cut (splitPosition y) a).eq.symm v
  by_cases hj:j=0
  · simp only [hj,if_true,sub_zero,h]
  · simp only [hj,if_false,ContinuousLinearMap.sub_apply,map_sub,h]

omit [CompleteSpace H] in
theorem actualTranslate_cancel (y : Momentum) (x : S.resolution.smooth) :
    S.translate (-y) (S.translate y x)=x := by
  apply Subtype.ext
  change S.move (-y) (S.move y (x:H))=x
  rw [←ContinuousLinearMap.mul_apply,←S.move_add,neg_add_cancel,S.move_zero,
      ContinuousLinearMap.one_apply]

variable (e : ℕ → ℝ) (hp : ∀ n,0<e n)
variable (F : ℕ → Module.End ℂ S.resolution.smooth) (d : ℕ)

def actualShiftRows (x : ℕ → Momentum) : ℕ → Module.End ℂ S.resolution.smooth :=
  fun i=>S.shiftCore (x i) (F i)

include hp in
omit [CompleteSpace H] in
theorem actualRawEq13_shiftRows (hF : ActualRawEq13 S e F d) (x : ℕ → Momentum) :
    ActualRawEq13 S e (actualShiftRows S F x) d := by
  intro N
  obtain ⟨C,hC,h⟩:=hF N
  refine ⟨C,hC,fun i j k v=>?_⟩
  let y:=x i
  have hv:=h i j k (S.move (-y) v)
  have hwin := actualRawWindowCore_move S (e i) k (-y) v
  change ‖actualEnergyWindow S (e i) j
      (S.translate y (F i (S.translate (-y) (actualRawWindowCore S (e i) k v))))‖≤_
  rw [←hwin]
  change ‖actualEnergyWindow S (e i) j
    (S.move y (F i (actualRawWindowCore S (e i) k (S.move (-y) v))))‖≤_
  rw [actualEnergyWindow_move S (e i) (hp i).le j y]
  have hn (z : Momentum) (u : H) : ‖S.move z u‖=‖u‖ := S.unitary _ _
  simpa only [hn] using hv

omit [CompleteSpace H] in
theorem actualShiftRows_formal (G : ℕ → Module.End ℂ S.resolution.smooth)
    (h : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(G i v:H)⟫_ℂ)
    (x : ℕ → Momentum) :
    ∀ i (u v:S.resolution.smooth),
      ⟪(actualShiftRows S F x i u:H),(v:H)⟫_ℂ =
      ⟪(u:H),(actualShiftRows S G x i v:H)⟫_ℂ := by
  intro i u v
  let y:=x i
  change ⟪S.move y (F i (S.translate (-y) u)),(v:H)⟫_ℂ =
    ⟪(u:H),S.move y (G i (S.translate (-y) v))⟫_ℂ
  rw [S.move_inner]
  change ⟪(F i (S.translate (-y) u):H),(S.translate (-y) v:H)⟫_ℂ = _
  rw [h i]
  have e := S.move_inner (-y) (u:H) (G i (S.translate (-y) v):H)
  simpa only [neg_neg] using e

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalSmoothCut_move
#print axioms XuGap.ActualUltraPreHilbert.actualRawWindowCore_move
#print axioms XuGap.ActualUltraPreHilbert.actualEnergyWindow_move
#print axioms XuGap.ActualUltraPreHilbert.actualTranslate_cancel
#print axioms XuGap.ActualUltraPreHilbert.actualRawEq13_shiftRows
#print axioms XuGap.ActualUltraPreHilbert.actualShiftRows_formal
end ActualUltraPreHilbert
end XuGap
