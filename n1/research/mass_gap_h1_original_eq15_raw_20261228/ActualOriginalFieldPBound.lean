import XuGap.ActualOriginalFieldPolyRows
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (T : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (F FA : ℕ→Module.End ℂ T.resolution.smooth)
variable (hFA : ∀ i (u v:T.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(FA i v:H)⟫_ℂ)
variable (HF : OriginalRowModel T e hp F)

include hp HF hFA in
theorem actualOriginalField_p_bound (i:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ v:T.resolution.smooth,
      ‖(F i v:H)‖≤C*T.resolution.pieces.p (HF.degree+3) v := by
  obtain ⟨C,hC,hPoly⟩ := actualOriginalColumn_poly_fromRows T e hp F HF
  obtain ⟨M,hM⟩ := exists_nat_ge (e i)⁻¹
  let a : ℝ := C*(1+(M:ℝ))^(HF.degree+1)
  have ha : 0≤a := by unfold a; positivity
  let d (j:ℕ) := a/(1+(j:ℝ))^2
  have hd (j:ℕ) : 0≤d j := by unfold d; positivity
  have hs : Summable d := by
    have h := ((Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num)).comp_injective
      (show Function.Injective (fun n:ℕ=>1+n) from fun a b h=>Nat.add_left_cancel h)
    convert h.mul_left a using 1
    funext n
    unfold d
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    ring
  refine ⟨∑' j,d j,tsum_nonneg hd,fun v=>?_⟩
  have hTerm (j:ℕ) : ‖(F i (actualEvenWindowCore T (1/2) j v):H)‖≤
      d j*T.resolution.pieces.p (HF.degree+3) v := by
    let m := M*(j+1)
    have hE : (j:ℝ)+1≤e i*m := by
      unfold m
      push_cast
      have h := mul_le_mul_of_nonneg_left hM (hp i).le
      rw [mul_inv_cancel₀ (hp i).ne'] at h
      nlinarith only [h,Nat.cast_nonneg (α:=ℝ) j,mul_nonneg (show 0≤e i*(M:ℝ)-1 by linarith)
        (Nat.cast_nonneg (α:=ℝ) j)]
    have hEq : originalSmoothCut T (e i*m) (T.resolution.band j v)=actualEvenWindowCore T (1/2) j v := by
      apply Subtype.ext
      rw [actualEvenWindowCore_apply T (1/2) (by norm_num),actualEvenWindow_half_resolution T]
      exact actualPhysicalBand_low_cut T j _ hE v
    have hA := hPoly m i (T.resolution.band j v)
    change ‖(F i (originalSmoothCut T (e i*m) (T.resolution.band j v)):H)‖≤_ at hA
    rw [hEq] at hA
    have hm : 1+(m:ℝ)≤(1+(M:ℝ))*(1+(j:ℝ)) := by unfold m;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    have hP := T.resolution.pieces.dom (HF.degree+3) j v
    refine hA.trans ?_
    unfold d
    have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hm (HF.degree+1)) hC) (norm_nonneg (T.resolution.band j v))
    have hp' : (1+(j:ℝ))^(HF.degree+3)*‖T.resolution.band j v‖≤T.resolution.pieces.p (HF.degree+3) v := hP
    refine hB.trans ?_
    have heq : C*((1+(M:ℝ))*(1+(j:ℝ)))^(HF.degree+1)*‖T.resolution.band j v‖*(1+(j:ℝ))^2 =
        a*((1+(j:ℝ))^(HF.degree+3)*‖T.resolution.band j v‖) := by
      unfold a
      rw [mul_pow,show HF.degree+3=(HF.degree+1)+2 by omega,pow_add]
      ring
    have h := mul_le_mul_of_nonneg_left hp' ha
    rw [← heq] at h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity : 0<(1+(j:ℝ))^2)).2 h
  let a₀ := F i v
  let z (N:ℕ) := ∑ j∈Finset.range (N+1),F i (actualEvenWindowCore T (1/2) j v)
  have hEq (N:ℕ) : z N=F i (originalSmoothCut T ((1/2:ℝ)*(2*((N:ℝ)+1))) v) := by
    dsimp [z]
    rw [← map_sum,actualEvenWindowCore_sum T (1/2) (by norm_num)]
  have hB (N:ℕ) : ‖(z N:H)‖≤(∑' j,d j)*T.resolution.pieces.p (HF.degree+3) v := by
    rw [show (z N:H)=∑ j∈Finset.range (N+1),(F i (actualEvenWindowCore T (1/2) j v):H) from Submodule.coe_sum _ _ _]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _=>hTerm j)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun j _=>hd j)) (apply_nonneg _ _)
  have hPair (N:ℕ) : ⟪(z N:H),(a₀:H)⟫_ℂ=
      ⟪T.cut ((1/2:ℝ)*(2*((N:ℝ)+1))) v,(FA i a₀:H)⟫_ℂ := by rw [hEq,hFA];rfl
  have hT : Tendsto (fun N=>⟪(z N:H),(a₀:H)⟫_ℂ) atTop (𝓝 ⟪(a₀:H),(a₀:H)⟫_ℂ) := by
    simp_rw [hPair]
    rw [show ⟪(a₀:H),(a₀:H)⟫_ℂ=⟪(v:H),(FA i a₀:H)⟫_ℂ from hFA i v a₀]
    exact (actualEvenWindow_cut_tendsto T (1/2) (by norm_num) v).inner tendsto_const_nhds
  have hL : RCLike.re ⟪(a₀:H),(a₀:H)⟫_ℂ≤
      (∑' j,d j)*T.resolution.pieces.p (HF.degree+3) v*‖(a₀:H)‖ :=
    le_of_tendsto (RCLike.continuous_re.continuousAt.tendsto.comp hT)
      (Eventually.of_forall fun N=>(RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hB N) (norm_nonneg _))))
  by_cases h0 : (a₀:H)=0
  · change ‖(a₀:H)‖≤_
    rw [h0,norm_zero]
    exact mul_nonneg (tsum_nonneg hd) (apply_nonneg _ _)
  have ha₀ : 0<‖(a₀:H)‖ := norm_pos_iff.mpr h0
  rw [inner_self_eq_norm_sq,sq] at hL
  exact le_of_mul_le_mul_right hL ha₀

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalField_p_bound
end ActualUltraPreHilbert
end XuGap