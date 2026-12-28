import XuGap.ActualOriginalVariationFromEq13
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (T : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (F : ℕ→Module.End ℂ T.resolution.smooth) (HF : OriginalRowModel T e hp F)

include hp HF in
theorem actualOriginalColumn_poly_fromRows :
    ∃ C:ℝ,0≤C ∧ ∀ m i:ℕ,∀ v:H,
      ‖originalUncutColumn T e F m i v‖≤C*(1+(m:ℝ))^(HF.degree+1)*‖v‖ := by
  obtain ⟨B,hB,hR⟩ := HF.rows (HF.degree+2)
  let a : ℝ := 4*2^HF.degree*B
  have ha : 0≤a := by unfold a; positivity
  refine ⟨2^HF.degree*a,by positivity,fun m i v=>?_⟩
  have hEq : originalSmoothCut T (e i*(2*((m:ℝ)+1))) (T.cut (e i*m) v)=
      originalSmoothCut T (e i*m) v := by
    apply Subtype.ext
    change T.cut (e i*(2*((m:ℝ)+1))) (T.cut (e i*m) v)=T.cut (e i*m) v
    rw [← ContinuousLinearMap.mul_apply,T.nested_reverse_actual]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (hp i).le
  change ‖(F i (originalSmoothCut T (e i*m) v):H)‖≤_
  rw [← hEq,← actualEvenWindowCore_sum T (e i) (hp i).le m,map_sum,Submodule.coe_sum]
  refine (norm_sum_le _ _).trans ?_
  have hTerm (k:ℕ) (hk:k∈Finset.range (m+1)) :
      ‖(F i (actualEvenWindowCore T (e i) k (T.cut (e i*m) v)):H)‖≤
        a*(2*(1+(m:ℝ)))^HF.degree*‖v‖ := by
    have h := actualEvenWindow_wholeColumn T (e i) (hp i) (F i) k (T.cut (e i*m) v) HF.degree hB
      (fun j=>by
        rw [← actualOriginalEvenRow_native T e (fun i=>(hp i).le) F HF.bounds.1 HF.bounds.2 j k i]
        exact (nativeWindowData T e (actualOriginalNativeBlocks T e (fun i=>(hp i).le) F
          HF.bounds.1 HF.bounds.2) (2*j) (2*k) i).le_of_opNorm_le (hR _ _ _) _)
    have hK : (1+((2*k:ℕ):ℝ))≤2*(1+(m:ℝ)) := by
      have hkm : (k:ℝ)≤m := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      push_cast
      linarith
    calc
      _ ≤ a*(1+((2*k:ℕ):ℝ))^HF.degree*‖T.cut (e i*m) v‖ := h
      _ ≤ a*(2*(1+(m:ℝ)))^HF.degree*‖v‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK _) ha)
          ((T.cut_band (e i*m)).apply v) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum (fun k hk=>hTerm k hk)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_pow,pow_succ]
  ring

theorem actualEvenWindow_half_resolution (j:ℕ) : actualEvenWindow T (1/2) j=T.resolution.band j := by
  change T.read (actualEnergyWindowSymbol (1/2) (2*j))=T.read (sliceSymbol j)
  congr 1
  funext p
  unfold actualEnergyWindowSymbol sliceSymbol
  have h1 : (1/2:ℝ)*(((2*j:ℕ):ℝ)+2)=(j:ℝ)+1 := by push_cast;ring
  have h2 : (1/2:ℝ)*((2*j:ℕ):ℝ)=(j:ℝ) := by push_cast;ring
  rw [h1,h2]
  have hz : (2*j=0) ↔ j=0 := by omega
  simp only [hz,and_comm]

theorem actualPhysicalBand_low_cut (j:ℕ) (E:ℝ) (hE : (j:ℝ)+1≤E) (v:H) :
    T.cut E (T.resolution.band j v)=T.resolution.band j v := by
  change T.read (energySymbol E) (T.read (sliceSymbol j) v)=_
  rw [←ContinuousLinearMap.mul_apply,←T.mul (energySymbol_bounded _) (slice_bounded _)]
  change T.read (fun p=>energySymbol E p*sliceSymbol j p) v=T.read (sliceSymbol j) v
  apply congrArg (fun f=>T.read f v)
  funext p
  unfold sliceSymbol
  split
  next h => simp [energySymbol,h.2.trans hE]
  next h => simp

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalColumn_poly_fromRows
#print axioms XuGap.ActualUltraPreHilbert.actualEvenWindow_half_resolution
#print axioms XuGap.ActualUltraPreHilbert.actualPhysicalBand_low_cut
end ActualUltraPreHilbert
end XuGap