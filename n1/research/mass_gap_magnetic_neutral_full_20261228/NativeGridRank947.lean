import XuGap.NativeGridChargedGram947
namespace XuGap.NativeGridRank947
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.NativeGridStep947 XuGap.NativeGridCells947 XuGap.NativeGridChargedGram947
open XuGap.NativeGridReferenceGram947
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundFrameActual947

variable {I J E:Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Entrywise Gram convergence of the actual site rows is enough for
finite-rank lower columns. The proof uses a finite coefficient sum,
not an assumed spectral projector. -/
theorem independent_of_gram_error (v:I→J→E) (ε:ℝ) (_hε:0≤ε)
    (hsmall:(Fintype.card I:ℝ)*ε<1)
    (h:∀ p q,‖(if p=q then (1:ℂ) else 0)-∑ j:J,⟪v p j,v q j⟫_ℂ‖≤ε) :
    LinearIndependent ℂ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let A (p q:I) := ∑ j:J,⟪v p j,v q j⟫_ℂ
  have hz (p:I) : (∑ q:I,c q*A p q)=0 := by
    have hsite (j:J) : (∑ q:I,c q • v q j)=0 := by
      have h := congrFun hc j
      simpa using h
    unfold A
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    simp_rw [←inner_smul_right]
    rw [←inner_sum,hsite j,inner_zero_right]
  have hsum (p:I) : c p=∑ q:I,c q*((if p=q then (1:ℂ) else 0)-A p q) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,hz p,sub_zero,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  let S := ∑ q:I,‖c q‖
  have hp (p:I) : ‖c p‖≤ε*S := by
    rw [hsum p]
    calc
      _≤∑ q:I,‖c q*((if p=q then (1:ℂ) else 0)-A p q)‖:=norm_sum_le _ _
      _≤∑ q:I,‖c q‖*ε:=by
        apply Finset.sum_le_sum
        intro q hq
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h p q) (norm_nonneg _)
      _=ε*S:=by rw [←Finset.sum_mul,mul_comm]
  have hS : S≤ (Fintype.card I:ℝ)* (ε*S) := by
    simpa [S] using Finset.sum_le_sum (fun p (_:p∈Finset.univ)=>hp p)
  have hS0 : 0≤S := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have he : S=0 := by
    nlinarith
  exact norm_eq_zero.mp (le_antisymm (by simpa [he] using hp i) (norm_nonneg _))

theorem native_gram_eventual_independent (f:I→Position→E)
    (h:∀ p q,∃ C:ℝ,0≤C ∧ ∀ N:ℕ,0 < N→
      ‖(if p=q then (1:ℂ) else 0)-
        ∑ j:Site N,⟪nativeSample N (f p) j,nativeSample N (f q) j⟫_ℂ‖≤C/(N:ℝ)) :
    ∃ N₀:ℕ,∀ N≥N₀,LinearIndependent ℂ (fun p=>nativeSample N (f p)) := by
  classical
  choose C hC hbound using h
  let B := ∑ p:I,∑ q:I,C p q
  have hB : 0≤B := Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>hC _ _))
  obtain ⟨N₀,hN₀⟩:=exists_nat_gt ((Fintype.card I:ℝ)*B+1)
  refine ⟨N₀,fun N hN=>?_⟩
  have hn : 0 < (N:ℝ) := by
    have := (show (N₀:ℝ)≤N by exact_mod_cast hN)
    have h0 : 0≤(Fintype.card I:ℝ)*B:=by positivity
    linarith
  have hN' : 0<N := by exact_mod_cast hn
  have hh : (Fintype.card I:ℝ)*B<(N:ℝ):=by
    have := (show (N₀:ℝ)≤N by exact_mod_cast hN)
    linarith
  apply independent_of_gram_error _ (B/N) (by positivity)
  · rw [←mul_div_assoc]; exact (div_lt_one hn).2 hh
  · intro p q
    apply (hbound p q N hN').trans
    apply div_le_div_of_nonneg_right _ hn.le
    exact (Finset.single_le_sum (fun z _=>hC p z) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (fun z _=>Finset.sum_nonneg (fun k _=>hC z k)) (Finset.mem_univ p))

theorem positive_native_columns_independent (m n:ℕ) (hm:0 < m) (hn:0 < n) :
    ∃ N₀:ℕ,∀ N≥N₀,LinearIndependent ℂ
      (fun p:Fin m × Fin n=>nativeSample N (positiveGroundCover m n hm hn p)) :=
  native_gram_eventual_independent _ (positive_actual_sample_gram m n hm hn)

theorem negative_native_columns_independent (m n:ℕ) (hm:0 < m) (hn:0 < n) :
    ∃ N₀:ℕ,∀ N≥N₀,LinearIndependent ℂ
      (fun p:Fin m × Fin n=>nativeSample N (negativeGroundCover m n hm hn p)) :=
  native_gram_eventual_independent _ (negative_actual_sample_gram m n hm hn)

end
end XuGap.NativeGridRank947
#print axioms XuGap.NativeGridRank947.independent_of_gram_error
#print axioms XuGap.NativeGridRank947.native_gram_eventual_independent
#print axioms XuGap.NativeGridRank947.positive_native_columns_independent
#print axioms XuGap.NativeGridRank947.negative_native_columns_independent
