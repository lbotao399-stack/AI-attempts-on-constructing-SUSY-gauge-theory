import XuGap.ActualOriginalVariationFromEq13
import XuGap.ActualOriginalUniformColumn
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (G : ℕ→Module.End ℂ T.resolution.smooth) (HG : OriginalRowModel T e hp G)
variable (m : ℕ)

include hp HG in
omit [CompleteSpace H] in
theorem actualOriginalColumn_tail_fromRows (C : ℝ)
    (hC : ∀ i v,‖originalUncutColumn T e G m i v‖≤C*‖v‖) :
    ∃ K:ℝ,0≤K ∧ ∀ n i:ℕ, ‖originalBoundedColumn T e G m C hC i-
      T.cut (e i*n)*originalBoundedColumn T e G m C hC i‖≤K/(1+(n:ℝ)) := by
  obtain ⟨B,hB,hR⟩ := HG.rows (3+HG.degree+2)
  let b : ℝ := 2^(3+HG.degree)*B*(∑ k∈Finset.range (m+1),(1+((2*k:ℕ):ℝ))^(3+HG.degree))
  have hb : 0≤b := by unfold b; positivity
  let d (j:ℕ) := 1/(1+((2*j:ℕ):ℝ))^2
  have hd (j:ℕ) : 0≤d j := by unfold d; positivity
  have hs : Summable d := by
    have h := ((Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num)).comp_injective
      (show Function.Injective (fun n:ℕ=>1+2*n) from fun a b h=>by change 1+2*a=1+2*b at h; omega)
    convert h using 1
    funext n
    unfold d
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨6*b*(∑' j,d j),by positivity,fun n i=>?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := originalUncutColumn T e G m i v
  have heq : originalSmoothCut T (e i*(2*((m:ℝ)+1))) (T.cut (e i*m) v)=
      originalSmoothCut T (e i*m) v := by
    apply Subtype.ext
    change T.cut (e i*(2*((m:ℝ)+1))) (T.cut (e i*m) v)=T.cut (e i*m) v
    rw [← ContinuousLinearMap.mul_apply,T.nested_reverse_actual]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (hp i).le
  have hW (j:ℕ) : (1+((2*j:ℕ):ℝ))^3*‖actualEvenWindow T (e i) j w‖≤b*‖v‖ := by
    have h := actualEvenWindow_weightedInput T (e i) (hp i) (G i) m j 3 HG.degree hB (T.cut (e i*m) v)
      (fun k=>by
        rw [← actualOriginalEvenRow_native T e (fun i=>(hp i).le) G HG.bounds.1 HG.bounds.2 j k i]
        exact (nativeWindowData T e (actualOriginalNativeBlocks T e (fun i=>(hp i).le) G
          HG.bounds.1 HG.bounds.2) (2*j) (2*k) i).le_of_opNorm_le (hR _ _ _) _)
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((T.cut_band (e i*m)).apply v) hb)
  let W (j:ℕ) := actualEvenWindow T (e i) j w
  let Z (j:ℕ) := W j-T.cut (e i*n) (W j)
  have hZ (j:ℕ) : ‖Z j‖≤(6*b/(1+(n:ℝ))*d j)*‖v‖ := by
    by_cases hj : 2*(j+1)≤n
    · have hCut : T.cut (e i*n) (W j)=W j := by
        unfold W actualEvenWindow
        rw [actualEnergyWindow_eq T (e i) (hp i).le]
        have hu : e i*(↑(2*j:ℕ)+2)≤e i*n := by
          apply mul_le_mul_of_nonneg_left _ (hp i).le
          exact_mod_cast (show 2*j+2≤n by omega)
        have h1 : T.cut (e i*n) (T.cut (e i*(↑(2*j:ℕ)+2)) w)=_ :=
          DFunLike.congr_fun (T.nested_reverse_actual hu) w
        by_cases hz : 2*j=0
        · simp only [hz,if_true,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,sub_zero]
          simpa only [hz] using h1
        · have hl : e i*((2*j:ℕ):ℝ)≤e i*n := by
            apply mul_le_mul_of_nonneg_left _ (hp i).le
            exact_mod_cast (show 2*j≤n by omega)
          simp only [hz,if_false,ContinuousLinearMap.sub_apply,map_sub]
          rw [h1,←ContinuousLinearMap.mul_apply,T.nested_reverse_actual hl]
      unfold Z
      rw [hCut,sub_self,norm_zero]
      positivity
    · have hn : 1+(n:ℝ)≤3*(1+((2*j:ℕ):ℝ)) := by
        have h : n≤2*j+1 := by omega
        have h' : (n:ℝ)≤((2*j:ℕ):ℝ)+1 := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α:=ℝ) (2*j)]
      have h₀ := (norm_sub_le (W j) (T.cut (e i*n) (W j))).trans
        (add_le_add_left ((T.cut_band (e i*n)).apply (W j)) _)
      refine h₀.trans ?_
      have hW' := hW j
      change (1+((2*j:ℕ):ℝ))^3 * ‖W j‖≤_ at hW'
      unfold d
      have hP : (‖W j‖+‖W j‖)*((1+(n:ℝ))*(1+((2*j:ℕ):ℝ))^2)≤6*b*‖v‖ := by
        calc
          _ = (‖W j‖+‖W j‖)*((1+((2*j:ℕ):ℝ))^2*(1+(n:ℝ))) := by ring
          _ ≤ (‖W j‖+‖W j‖)*((1+((2*j:ℕ):ℝ))^2*(3*(1+((2*j:ℕ):ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) (by positivity)
          _ = 6*((1+((2*j:ℕ):ℝ))^3*‖W j‖) := by ring
          _ ≤ _ := by linarith [hW']
      have hD := (le_div_iff₀ (by positivity : 0<(1+(n:ℝ))*(1+((2*j:ℕ):ℝ))^2)).2 hP
      refine hD.trans_eq ?_
      field_simp
  have hLim : Tendsto (fun N:ℕ=>∑ j∈Finset.range (N+1),Z j) atTop
      (𝓝 (w-T.cut (e i*n) w)) := by
    have h := actualEvenWindow_cut_tendsto T (e i) (hp i) w
    apply (h.sub ((T.cut (e i*n)).continuous.continuousAt.tendsto.comp h)).congr'
    apply Eventually.of_forall
    intro N
    change T.cut (e i*(2*((N:ℝ)+1))) w - T.cut (e i*n) (T.cut (e i*(2*((N:ℝ)+1))) w) = ∑ j∈Finset.range (N+1),Z j
    unfold Z W
    rw [Finset.sum_sub_distrib,← map_sum,←ContinuousLinearMap.sum_apply,actualEvenWindow_sum T (e i) (hp i).le]
  have hNorm := le_of_tendsto hLim.norm (Eventually.of_forall fun N=> (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (fun j _=>hZ j)).trans (by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ (fun j _=>hd j)) (by positivity)) (norm_nonneg _))))
  change ‖w-T.cut (e i*n) w‖≤6*b*(∑' j,d j)/(1+(n:ℝ))*‖v‖
  exact hNorm.trans_eq (by ring)

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalColumn_tail_fromRows
end ActualUltraPreHilbert
end XuGap