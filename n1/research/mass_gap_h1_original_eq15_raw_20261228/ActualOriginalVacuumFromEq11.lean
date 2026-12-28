import XuGap.ActualOriginalVariationFromEq13
import XuGap.ActualScaledVacuumBound
import Mathlib.Analysis.Normed.Group.Tannery
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (G : ℕ→Module.End ℂ T.resolution.smooth)
variable (HG : OriginalRowModel T e hp G)
variable (Ω : T.resolution.smooth) (hΩ : T.cut 0 Ω=Ω)

include hp HG hΩ in
theorem actualOriginalVacuum_zero_fromRows (hCut : ∀ n:ℕ,Tendsto
    (fun i=>‖T.cut (e i*n) (G i Ω:H)‖) atTop (𝓝 0)) :
    Tendsto (fun i=>‖(G i Ω:H)‖^2) atTop (𝓝 0) := by
  let A (i n : ℕ) := actualEvenWindow T (e i) n (G i Ω)
  obtain ⟨C,hC,hR⟩ := HG.rows (HG.degree+2)
  let B (n:ℕ) := (C*‖(Ω:H)‖)/(1+((2*n:ℕ):ℝ))^2
  have hSum : Summable B := by
    have h := ((Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num)).comp_injective
      (show Function.Injective (fun n:ℕ=>1+2*n) from fun a b h=>by change 1+2*a=1+2*b at h; omega)
    convert h.mul_left (C*‖(Ω:H)‖) using 1
    funext n
    unfold B
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hB (i n:ℕ) : ‖A i n‖≤B n := by
    have hEq : actualEvenWindowCore T (e i) 0 Ω=Ω := by
      apply Subtype.ext
      rw [actualEvenWindowCore_apply T (e i) (hp i).le]
      simp only [actualEvenWindow,mul_zero,actualEnergyWindow_eq T (e i) (hp i).le,
        if_true,sub_zero,Nat.cast_zero,zero_add]
      rw [← hΩ,← ContinuousLinearMap.mul_apply,T.nested_reverse_actual (mul_nonneg (hp i).le (by norm_num:0≤(2:ℝ)))]
    have hr := (((nativeWindowData T e (actualOriginalNativeBlocks T e (fun i=>(hp i).le) G
      HG.bounds.1 HG.bounds.2)) (2*n) 0 i).le_of_opNorm_le (hR (2*n) 0 i)) (Ω:H)
    rw [actualOriginalEvenRow_native T e (fun i=>(hp i).le) G HG.bounds.1 HG.bounds.2 n 0 i Ω,hEq] at hr
    refine hr.trans_eq ?_
    unfold B
    simp only [Nat.cast_zero,add_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n))]
    rw [pow_add]
    field_simp
    ring
  have hT (n:ℕ) : Tendsto (fun i=>A i n) atTop (𝓝 0) := by
    unfold A actualEvenWindow
    by_cases hn : 2*n=0
    · have hz : n=0 := by omega
      subst n
      simp only [mul_zero,actualEnergyWindow_eq T _ (hp _).le,if_true,sub_zero,Nat.cast_zero,zero_add]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hCut 2)
    · have h1 := tendsto_zero_iff_norm_tendsto_zero.mpr (hCut (2*n+2))
      have h2 := tendsto_zero_iff_norm_tendsto_zero.mpr (hCut (2*n))
      simpa only [actualEnergyWindow_eq T _ (hp _).le,hn,if_false,ContinuousLinearMap.sub_apply,
        Nat.cast_add,Nat.cast_ofNat,sub_zero] using h1.sub h2
  have hV := tendsto_tsum_of_dominated_convergence (f:=A) (g:=fun _=>0) hSum hT
    (Eventually.of_forall hB)
  have hEq (i:ℕ) : (∑' n,A i n)=(G i Ω:H) := by
    have hs : Summable (A i) := hSum.of_norm_bounded _ (hB i)
    have ht := hs.hasSum.tendsto_sum_nat
    have ht' := actualEvenWindow_cut_tendsto T (e i) (hp i) (G i Ω)
    refine tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1)) (ht'.congr' ?_)
    apply Eventually.of_forall
    intro N
    change T.cut (e i*(2*((N:ℝ)+1))) (G i Ω:H)=∑ n∈Finset.range (N+1),A i n
    unfold A
    rw [← ContinuousLinearMap.sum_apply,actualEvenWindow_sum T (e i) (hp i).le]
  simp_rw [hEq,tsum_zero] at hV
  simpa using hV.norm.pow 2

variable {L ι : Type*} [Group L] [TopologicalSpace L] (X : ContinuumSector T L ι)
variable (l : ι) (f : SpaceTest) (hf : HasCompactSupport (⇑f:Momentum→ℂ)) (a : ℕ→ℂ)
variable (hG : ∀ i,G i=a i • (X.fields.smear l (actualScaleProfile (e i) f)).act)

include hp HG hG hf in
theorem actualOriginalVacuum_zero_fromPoint (hPoint : ∀ n:ℕ,Tendsto
    (fun i=>‖a i • physicalPoint (X.fields.form l) (e i*n) 0 X.fields.vacuum‖) atTop (𝓝 0)) :
    Tendsto (fun i=>‖(G i X.fields.vacuum:H)‖^2) atTop (𝓝 0) := by
  apply actualOriginalVacuum_zero_fromRows T e hp G HG X.fields.vacuum X.ground
  intro n
  apply squeeze_zero (fun _=>norm_nonneg _)
    (fun i=>?_ )
    (by simpa only [mul_zero] using (hPoint n).const_mul (∫ x,‖f x‖))
  rw [hG i,LinearMap.smul_apply,Submodule.coe_smul,map_smul,norm_smul,norm_smul]
  have h := actualScaledVacuum_cut_bound X l (hp i) (mul_nonneg (hp i).le (Nat.cast_nonneg n)) f hf
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalVacuum_zero_fromRows
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalVacuum_zero_fromPoint
end ActualUltraPreHilbert
end XuGap