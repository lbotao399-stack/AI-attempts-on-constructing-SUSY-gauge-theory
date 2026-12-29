import XuGap.ActualCenterProjectionUnique
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterIndicator_inter (A B:Set X) (x:X):
    actualCenterIndicator (A∩B) x=actualCenterIndicator A x*actualCenterIndicator B x:=by
  by_cases ha:x∈A <;> by_cases hb:x∈B <;> simp [actualCenterIndicator,ha,hb]
omit [CompleteSpace H] in
theorem actualCenterStrongProd (a b:ℕ→H→L[ℂ]H) (A B:H→L[ℂ]H)
    (ha:∀ n,‖a n‖≤1) (hA:∀ v,Tendsto (fun n=>a n v) atTop (𝓝 (A v)))
    (hB:∀ v,Tendsto (fun n=>b n v) atTop (𝓝 (B v))) (v:H):
    Tendsto (fun n=>(a n*b n) v) atTop (𝓝 ((A*B) v)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1: Tendsto (fun n=>‖b n v-B v‖) atTop (𝓝 0):=
    tendsto_iff_norm_sub_tendsto_zero.1 (hB v)
  have h2:Tendsto (fun n=>‖a n (B v)-A (B v)‖) atTop (𝓝 0):=
    tendsto_iff_norm_sub_tendsto_zero.1 (hA (B v))
  have hh:=h1.add h2
  simp only [add_zero] at hh
  apply squeeze_zero (fun _=>norm_nonneg _) _ hh
  intro n
  change ‖a n (b n v)-A (B v)‖≤‖b n v-B v‖+‖a n (B v)-A (B v)‖
  calc
    _ = ‖a n (b n v-B v)+(a n (B v)-A (B v))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (by simpa only [one_mul] using (a n).le_of_opNorm_le (ha n) (b n v-B v)) _)
theorem actualCenterProjection_meet (A B:Set X) (hA:MeasurableSet A) (hB:MeasurableSet B):
    actualCenterProjection T hT w hw A*actualCenterProjection T hT w hw B=
      actualCenterProjection T hT w hw (A∩B):=by
  rw [actualCenterProjection_read T hT w hw A hA,actualCenterProjection_read T hT w hw B hB]
  let P:=actualCenterProjectionData T hT w hw A hA
  let Q:=actualCenterProjectionData T hT w hw B hB
  apply actualCenterProjection_unique T hT w hw (A∩B) (hA.inter hB) (fun n=>P.approx n*Q.approx n)
  · intro i
    let μ:=actualCenterScalarMeasure T (w i)
    have h1:=P.L2read i
    have h2:=Q.L2read i
    have hL:=h2.add h1
    simp only [zero_add] at hL
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
    · exact Eventually.of_forall fun _=>bot_le
    · refine Eventually.of_forall fun n=>?_
      let a:=fun x=>P.approx n x*(Q.approx n x-actualCenterIndicator B x)
      let b:=fun x=>(P.approx n x-actualCenterIndicator A x)*actualCenterIndicator B x
      have he:(fun x=>(P.approx n*Q.approx n) x-actualCenterIndicator (A∩B) x)=(a+b):=by
        funext x
        change P.approx n x*Q.approx n x-actualCenterIndicator (A∩B) x=a x+b x
        rw [actualCenterIndicator_inter]
        dsimp [a,b]
        ring
      rw [he]
      have ha: AEStronglyMeasurable a μ:=by
        exact ((P.approx n).continuous.aestronglyMeasurable).mul
          (((Q.approx n).continuous.aestronglyMeasurable).sub ((measurable_const.indicator hB).aestronglyMeasurable))
      have hb: AEStronglyMeasurable b μ:=by
        exact (((P.approx n).continuous.aestronglyMeasurable).sub ((measurable_const.indicator hA).aestronglyMeasurable)).mul
          ((measurable_const.indicator hB).aestronglyMeasurable)
      refine (eLpNorm_add_le ha hb (by norm_num)).trans (add_le_add ?_ ?_)
      · apply eLpNorm_mono_ae
        exact Eventually.of_forall fun x=>by
          dsimp [a]
          rw [abs_mul,abs_of_nonneg (P.bounded n x).1]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (P.bounded n x).2 (abs_nonneg _)
      · apply eLpNorm_mono_ae
        exact Eventually.of_forall fun x=>by
          dsimp [b]
          rw [abs_mul]
          have hh:|actualCenterIndicator B x|≤1:=by by_cases hx:x∈B <;> simp [actualCenterIndicator,hx]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  · intro v
    simp only [actualCenterRealContinuous_mul,map_mul]
    apply actualCenterStrongProd _ _ P.proj Q.proj ?_ P.strong Q.strong v
    intro n
    apply (hT _).trans
    apply (ContinuousMap.norm_le _ (by norm_num:0≤(1:ℝ))).2
    intro x
    change ‖((P.approx n x:ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.bounded n x).1]
    exact (P.bounded n x).2
#print axioms XuGap.actualCenterIndicator_inter
#print axioms XuGap.actualCenterStrongProd
#print axioms XuGap.actualCenterProjection_meet
end XuGap
