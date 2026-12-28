import XuGap.ActualRapidBandMapOfBlocks
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (R:UnitResolution H) (D:ℕ→ℕ→H→L[ℂ] H)
 (hL:∀ j k,R.band j*D j k=D j k)
 (hRows:∀ p:ℕ,∃ C:ℝ,∃ m:ℕ,0≤C∧∀ j k:ℕ,(1+(j:ℝ))^p*‖D j k‖≤C*(1+(k:ℝ))^m)
include hL hRows in
theorem actualBlockMap_slice_value (j:ℕ) (v:R.smooth):
    R.band j ((actualRapidBandMapOfBlocks R D hL hRows).value R v)
      =∑' k,D j k (R.band k v):=by
  let A:=actualRapidBandMapOfBlocks R D hL hRows
  unfold ActualRapidBandMap.value
  have h:=A.series_summable R v
  change Summable (fun k=>actualBlockColumn D k (R.band k v)) at h
  change R.band j (∑' k,actualBlockColumn D k (R.band k v))=_
  rw [(R.band j).map_tsum h]
  congr 1
  funext k
  exact actualBlockColumn_slice R D hL hRows j k (R.band k v)
theorem actualBlockMap_uniform_pBound (p:ℕ) (C:ℝ) (m:ℕ) (hC:0≤C)
    (h:∀ j k:ℕ,(1+(j:ℝ))^p*‖D j k‖≤C*(1+(k:ℝ))^m)
    (v:R.smooth):
    R.pieces.p p ((actualRapidBandMapOfBlocks R D hL hRows).linear R v)≤
      2*C*R.pieces.p (m+2) v:=by
  let A:=actualRapidBandMapOfBlocks R D hL hRows
  apply R.pieces.least
  intro j
  change (1+(j:ℝ))^p*‖R.band j (A.value R v)‖≤_
  have ht:=((R.band j).continuous.continuousAt.tendsto.comp (A.value_tendsto R v)).norm.const_mul ((1+(j:ℝ))^p)
  apply le_of_tendsto ht
  exact Eventually.of_forall fun n=>by
    change (1+(j:ℝ))^p*‖R.band j (∑ k∈Finset.range n,actualBlockColumn D k (R.band k v))‖≤_
    rw [map_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _=>?_).trans ((band_series (mul_nonneg hC (apply_nonneg _ _)) n).trans_eq (by ring))
    rw [actualBlockColumn_slice R D hL hRows]
    have hB:=mul_le_mul_of_nonneg_right (h j k) (norm_nonneg (R.band k v))
    refine (mul_le_mul_of_nonneg_left ((D j k).le_opNorm _) (by positivity)).trans ?_
    rw [←mul_assoc]
    refine hB.trans ?_
    rw [mul_one_div,le_div_iff₀ (by positivity : 0<(1+(k:ℝ))^2)]
    have hh:=mul_le_mul_of_nonneg_left (R.pieces.dom (m+2) k v) hC
    change C*((1+(k:ℝ))^(m+2)*‖R.band k v‖)≤_ at hh
    rw [pow_add] at hh
    convert hh using 1;ring
variable (seq:ℕ→ℕ→ℕ→H→L[ℂ] H)
 (hLs:∀ n j k,R.band j*seq n j k=seq n j k)
 (hUniform:∀ p:ℕ,∃ C:ℝ,∃ m:ℕ,0≤C∧
    (∀ n j k:ℕ,(1+(j:ℝ))^p*‖seq n j k‖≤C*(1+(k:ℝ))^m)∧
    (∀ j k:ℕ,(1+(j:ℝ))^p*‖D j k‖≤C*(1+(k:ℝ))^m))
def actualBlockSeqRows (n:ℕ) :∀ p:ℕ,∃ C:ℝ,∃ m:ℕ,0≤C∧∀ j k:ℕ,
    (1+(j:ℝ))^p*‖seq n j k‖≤C*(1+(k:ℝ))^m:=by
  intro p
  obtain ⟨C,m,hC,h, _⟩:=hUniform p
  exact ⟨C,m,hC,h n⟩
def actualBlockSeqMap (n:ℕ):ActualRapidBandMap R:=
  actualRapidBandMapOfBlocks R (seq n) (hLs n) (actualBlockSeqRows D seq hUniform n)
include hL hRows hLs hUniform in
theorem actualBlockSeq_slice_limit (hlim:∀ j k,Tendsto (fun n=>seq n j k) atTop (𝓝 (D j k))) (j:ℕ) (v:R.smooth):
    Tendsto (fun n=>R.band j ((actualBlockSeqMap R D seq hLs hUniform n).value R v)) atTop
      (𝓝 (R.band j ((actualRapidBandMapOfBlocks R D hL hRows).value R v))) :=by
  simp_rw [actualBlockSeqMap,actualBlockMap_slice_value]
  obtain ⟨C,m,hC,h,_⟩:=hUniform 0
  let b:=C*R.pieces.p (m+2) v
  have hb:0≤b:=mul_nonneg hC (apply_nonneg _ _)
  have hs:Summable (fun k:ℕ=>b*(1/(1+(k:ℝ))^2)):=by
    have h':Summable (fun k:ℕ=>1/((k:ℝ)+1)^2):=by
      simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ)))
    exact (h'.mul_left b).congr (fun k=>by rw [add_comm (k:ℝ)])
  apply tendsto_tsum_of_dominated_convergence (f:=fun n k=>seq n j k (R.band k v))
    (g:=fun k=>D j k (R.band k v)) hs
  · intro k
    exact ((ContinuousLinearMap.apply ℂ H (R.band k v)).continuous.tendsto _).comp (hlim j k)
  · exact Eventually.of_forall fun n k=>by
      refine ((seq n j k).le_opNorm _).trans ?_
      have hh:=h n j k
      rw [pow_zero,one_mul] at hh
      refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
      unfold b
      rw [mul_one_div,le_div_iff₀ (by positivity)]
      have h:=mul_le_mul_of_nonneg_left (R.pieces.dom (m+2) k v) hC
      change C*((1+(k:ℝ))^(m+2)*‖R.band k v‖)≤_ at h
      rw [pow_add] at h
      convert h using 1;ring
include hL hRows hLs hUniform in
theorem actualBlockSeq_p_limit (hlim:∀ j k,Tendsto (fun n=>seq n j k) atTop (𝓝 (D j k)))
    (p:ℕ) (v:R.smooth):
    Tendsto (fun n=>R.pieces.p p (((actualBlockSeqMap R D seq hLs hUniform n).linear R v)-
      ((actualRapidBandMapOfBlocks R D hL hRows).linear R v))) atTop (𝓝 0):=by
  let A (n:ℕ):=actualBlockSeqMap R D seq hLs hUniform n
  let B:=actualRapidBandMapOfBlocks R D hL hRows
  obtain ⟨C,m,hC,h,h'⟩:=hUniform (p+1)
  let b:=2*C*R.pieces.p (m+2) v
  have hb:0≤b:=by unfold b; positivity
  have hA (n:ℕ):R.pieces.p (p+1) (A n |>.linear R v)≤b:=
    actualBlockMap_uniform_pBound R (seq n) (hLs n) (actualBlockSeqRows D seq hUniform n) (p+1) C m hC (h n) v
  have hB:R.pieces.p (p+1) (B.linear R v)≤b:=
    actualBlockMap_uniform_pBound R D hL hRows (p+1) C m hC h' v
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt (2*b/(ε/2))
  have hsmall (j:ℕ) (hj:N≤j) (n:ℕ):
      (1+(j:ℝ))^p*‖R.pieces.piece j ((A n |>.linear R v)-B.linear R v)‖≤ε/2:=by
    have hd: R.pieces.p (p+1) ((A n |>.linear R v)-B.linear R v)≤2*b:=
      (map_sub_le_add _ _ _).trans ((add_le_add (hA n) hB).trans_eq (by ring))
    have h₁: (1+(j:ℝ))^p*‖R.pieces.piece j ((A n |>.linear R v)-B.linear R v)‖≤2*b/(1+(j:ℝ)):=by
      rw [le_div_iff₀ (by positivity)]
      have hh:=(R.pieces.dom (p+1) j ((A n |>.linear R v)-B.linear R v)).trans hd
      rw [pow_succ] at hh
      convert hh using 1;ring
    refine h₁.trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    have hnj:(N:ℝ)≤j:=by exact_mod_cast hj
    nlinarith
  have hfinite:∀ᶠ n:ℕ in atTop,∀ j∈Finset.range N,
      (1+(j:ℝ))^p*‖R.pieces.piece j ((A n |>.linear R v)-B.linear R v)‖≤ε/2:=by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hT:= (actualBlockSeq_slice_limit R D hL hRows seq hLs hUniform hlim j v).sub
      (tendsto_const_nhds (x:=R.band j (B.value R v)))
    have hh:Tendsto (fun n=>(1+(j:ℝ))^p*‖R.pieces.piece j ((A n |>.linear R v)-B.linear R v)‖) atTop (𝓝 0):=by
      simp only [map_sub]
      change Tendsto (fun n=>(1+(j:ℝ))^p*‖R.band j (A n |>.value R v)-R.band j (B.value R v)‖) atTop (𝓝 0)
      dsimp [A,B] at hT ⊢
      simpa only [sub_self,norm_zero,mul_zero] using hT.norm.const_mul ((1+(j:ℝ))^p)
    exact hh.eventually (eventually_le_nhds (half_pos hε))
  filter_upwards [hfinite] with n hn
  have hpn:R.pieces.p p ((A n |>.linear R v)-B.linear R v)≤ε/2:=by
    apply R.pieces.least
    intro j
    by_cases hj:j<N
    · exact hn j (Finset.mem_range.mpr hj)
    · exact hsmall j (Nat.le_of_not_gt hj) n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (apply_nonneg _ _)]
  exact hpn.trans_lt (by linarith)
#print axioms XuGap.actualBlockSeq_p_limit
#print axioms XuGap.actualBlockMap_slice_value
#print axioms XuGap.actualBlockMap_uniform_pBound
#print axioms XuGap.actualBlockSeq_slice_limit
end XuGap
