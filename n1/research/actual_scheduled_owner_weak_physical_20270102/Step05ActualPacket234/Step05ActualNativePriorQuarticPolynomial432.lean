import Step05ActualNativePriorQuarticCoverSum432
import Step05ActualNativePriorQuarticLeafPolynomial432
import Step05ActualNativeNumberedTensorForce432
import Step05ActualNativePriorLeadingPolynomialFubini432

/-! Genuine original unsigned inherited leading C3/C4 actions are
the exact complete rooted numbered finite tensor polynomials.
No fitted tensor, no lost cover/color/face channels, and absolute
summability is paid before both finite/Tsum interchanges. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance priorQuarticPolyN:NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val

theorem rawTopNativeActualPriorC3QuarticPolynomial432(η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)
    (hBank:rawTopActualC3PriorWeighted432 bank η)(A:V):
    rawTopDirectC3ChannelQuartic432 N bank A=
      rawTopNativeTensorPolynomial432 (rawTopNativeActualC3PriorQuarticTensor432 (N:=N) bank)
        (fun q:S=>A q.1 q.2):=by
  classical
  let I:=RawTopActualC3Label432×(Fin 2→LiftVector)
  let P:=fun q:Fin 4→S=>∏t:Fin 4,A (q t).1 (q t).2
  let F:=fun (x:Site N.val)(q:Fin 4→S)(z:I)=>bank z.2 z.1.1 z.1.2*
    rawTopNativeC3PriorQuarticRootTensor432 N x z.2 z.1.1 z.1.2 q
  let a:=fun z:I=>|bank z.2 z.1.1 z.1.2| *Real.exp (η*(rawTopActualC3RouteLength432 z.2:ℝ))
  let C:ℝ:=3*rawTopNativePriorQuarticUniformLeafCap432 η^3
  have ha:Summable a:=by
    apply (summable_prod_of_nonneg (fun z:I=>by unfold a;positivity)).mpr
    refine ⟨?_,(hasSum_fintype _).summable⟩
    intro p
    apply Summable.of_nonneg_of_le (fun _=>by unfold a;positivity) _ (hBank p)
    intro z
    unfold a
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hF(x:Site N.val)(q:Fin 4→S):Summable (F x q):=by
    apply Summable.of_norm_bounded (ha.mul_left C)
    intro z
    rw [Real.norm_eq_abs]
    unfold F C a
    rw [abs_mul]
    let ρ:=rawTopNativeJetAbsorbRate432 η 2
    let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=N) (k:=4) 1 ρ
    have hw(u:Fin 4→S):1≤w x u:=
      rawTopNativePriorTensorWeightOne432 1 ρ (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) x u
    have hRoot:|rawTopNativeC3PriorQuarticRootTensor432 N x z.2 z.1.1 z.1.2 q|≤
        3*rawTopNativePriorQuarticUniformLeafCap432 η^3*Real.exp (η*(rawTopActualC3RouteLength432 z.2:ℝ)):=by
      refine (le_mul_of_one_le_left (abs_nonneg _) (hw q)).trans ?_
      refine (Finset.single_le_sum (f:=fun u=>w x u* |rawTopNativeC3PriorQuarticRootTensor432 N x z.2 z.1.1 z.1.2 u|)
        (fun u _=>mul_nonneg (by linarith [hw u]) (abs_nonneg _)) (Finset.mem_univ q)).trans ?_
      simpa only [w,rawTopNativePriorTensorWeight432,rawTopNativePriorQuarticLeafWeight432,mul_comm] using
        (rawTopNativeC3PriorQuarticCoverMass432 (N:=N) (M:=N) 1 (by simp) η hη z.2 z.1.1 z.1.2).1 x
    exact (mul_le_mul_of_nonneg_left hRoot (abs_nonneg _)).trans_eq (by ring)
  unfold rawTopDirectC3ChannelQuartic432 rawTopNativeTensorPolynomial432
  apply Finset.sum_congr rfl
  intro x _
  have hP(z:I):bank z.2 z.1.1 z.1.2*(∑j:Fin 3,∏i:Fin 3,
      rawTopDirectC3Leaf432 N A x z.2 z.1.1 z.1.2 i (if i=j then 2 else 1))=
      ∑q:Fin 4→S,F x q z*P q:=by
    rw [rawTopNativePriorQuarticProductPolynomial432 N A x z.2 z.1.1 z.1.2,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold F P
    ac_rfl
  exact rawTopNativePriorLeadingPolynomialFubini432
    (fun z f c=>bank z f c*(∑j:Fin 3,∏i:Fin 3,rawTopDirectC3Leaf432 N A x z f c i (if i=j then 2 else 1)))
    (F x) P (hF x) (fun z f c=>hP ((f,c),z))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorC3QuarticPolynomial432
