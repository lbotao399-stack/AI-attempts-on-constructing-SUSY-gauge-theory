import ActualOldNativeBareFixedRadiusBudget432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
theorem actualOldNativeBareCommonCappedQuarter432:
    ∃a0:ℝ,0<a0∧∀{n:ℕ}[NeZero n]{Read:Type}(A:Op n)(rm:Link n→List Read)(a:ℝ),0≤a→a≤a0→
      let k:=actualOldNativeBareBlockLength432
      let H:=actualOldNativeBarePhysicalBlockBank432 A (2*k) rm 1 a
      let C:=fun (i j:ActualOldNativeSpinSite432 n)(_ : H.Path i j) (_ _ : Fin 3)=>
        if actualOldNativeBareBlockDist432 i.1 j.1≤2*k then 8*actualOldNativeBareBlockRho432^k else 0
      ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H C) (1/4):=by
  let k:=actualOldNativeBareBlockLength432
  let W:ℝ:=(32*(4*k+5:ℕ)^4:ℝ)
  have hW:0<W:=by dsimp [W];positivity
  let a0:=Real.log 2/W
  have ha0:0<a0:=div_pos (Real.log_pos (by norm_num)) hW
  refine ⟨a0,ha0,?_⟩
  intro n hn Read A rm a ha ha'
  let p:=8*actualOldNativeBareBlockRho432^k
  have hp:0≤p:=by dsimp [p,actualOldNativeBareBlockRho432];positivity
  have h:=actualOldNativeBareFixedRadiusBudget432 A (2*k) rm 1 a p hp
  refine actualNativePathBudgetMono432 _ _ _ h ?_
  have hw:Real.exp (a*1*(32*(2*(2*k)+5:ℕ)^4:ℝ))≤2:=by
    have he:(32*(2*(2*k)+5:ℕ)^4:ℝ)=W:=by dsimp [W];norm_cast
    rw [mul_one,he,←Real.exp_log (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    exact (le_div_iff₀ hW).mp ha'
  have hB:12*((2*(2*k)+1:ℕ):ℝ)^4*p≤1/8:=by
    have hs:=actualOldNativeBareBlockStaticQuarter432
    change 96*(4*(k:ℝ)+1)^4*actualOldNativeBareBlockRho432^k≤1/8 at hs
    convert hs using 1
    push_cast
    dsimp [p]
    ring
  have he:(1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ):=by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)];norm_num
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  simp only [Nat.cast_one]
  exact (mul_le_mul hw hB (by positivity) (by norm_num)).trans_eq (by norm_num)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCommonCappedQuarter432
