import Step05ActualNativePriorQuarticCoverMass432

/-! Complete inherited original C3 degree-four physical vertex.
The actual three coefficient-two placements and original weighted
curvature bank supply rooted/pinned absolute mass before period. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance quarticSumMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Q"=>RawTopNativePhysicalJetSlot432 N.val
local notation "X"=>Site N.val

def rawTopNativeActualC3PriorQuarticTensor432(bank:RawTopDirectC3Bank432)(x:X)(q:Fin 4→Q):ℝ:=
  ∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),bank a.2 a.1.1 a.1.2*
    rawTopNativeC3PriorQuarticRootTensor432 N x a.2 a.1.1 a.1.2 q

theorem rawTopNativeActualC3PriorQuarticTensorMass432(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (bank:RawTopDirectC3Bank432)(hBank:rawTopActualC3PriorWeighted432 bank η):
    let ρ:=rawTopNativeJetAbsorbRate432 η 2
    let B:=3*(rawTopNativePriorQuarticUniformLeafCap432 η)^3*
      (∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),|bank a.2 a.1.1 a.1.2| *
        Real.exp (η*(rawTopActualC3RouteLength432 a.2:ℝ)))
    (∀x:X,∑q:Fin 4→Q,rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*
      |rawTopNativeActualC3PriorQuarticTensor432 bank x q|≤B)∧
    (∀s:Fin 4,∀q0:Q,(∑x:X,∑q:Fin 4→Q,if q s=q0 then
      rawTopNativePriorTensorWeight432 (M:=M) L ρ x q* |rawTopNativeActualC3PriorQuarticTensor432 bank x q| else 0)≤B):=by
  classical
  intro ρ B
  let I:=RawTopActualC3Label432×(Fin 2→LiftVector)
  let a:=fun z:I=>|bank z.2 z.1.1 z.1.2| *Real.exp (η*(rawTopActualC3RouteLength432 z.2:ℝ))
  let C:ℝ:=3*(rawTopNativePriorQuarticUniformLeafCap432 η)^3
  let F:=fun (z:I)(x:X)(q:Fin 4→Q)=>bank z.2 z.1.1 z.1.2*
    rawTopNativeC3PriorQuarticRootTensor432 N x z.2 z.1.1 z.1.2 q
  let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=M) (k:=4) L ρ
  have hC:0≤C:=by unfold C rawTopNativePriorQuarticUniformLeafCap432 rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity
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
  have hw:∀x q,1≤w x q:=fun x q=>rawTopNativePriorTensorWeightOne432 L ρ (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) x q
  have hRoot(z:I)(x:X):∑q:Fin 4→Q,w x q* |F z x q|≤C*a z:=by
    have h:=(rawTopNativeC3PriorQuarticCoverMass432 (N:=N) (M:=M) L hn η hη z.2 z.1.1 z.1.2).1 x
    unfold F w a C
    simp only [abs_mul]
    have he:(∑q:Fin 4→Q,rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*
      (|bank z.2 z.1.1 z.1.2| * |rawTopNativeC3PriorQuarticRootTensor432 N x z.2 z.1.1 z.1.2 q|))=
        |bank z.2 z.1.1 z.1.2| *(∑q:Fin 4→Q,|rawTopNativeC3PriorQuarticRootTensor432 N x z.2 z.1.1 z.1.2 q| *
          rawTopNativePriorTensorWeight432 (M:=M) L ρ x q):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro q _;ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have hPin(z:I)(s:Fin 4)(q0:Q):(∑x:X,∑q:Fin 4→Q,if q s=q0 then w x q* |F z x q| else 0)≤C*a z:=by
    have h:=(rawTopNativeC3PriorQuarticCoverMass432 (N:=N) (M:=M) L hn η hη z.2 z.1.1 z.1.2).2 s q0
    unfold F w a C
    simp only [abs_mul]
    have he:(∑x:X,∑q:Fin 4→Q,if q s=q0 then rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*
      (|bank z.2 z.1.1 z.1.2| * |rawTopNativeC3PriorQuarticRootTensor432 N x z.2 z.1.1 z.1.2 q|) else 0)=
        |bank z.2 z.1.1 z.1.2| *(∑x:X,∑q:Fin 4→Q,if q s=q0 then |rawTopNativeC3PriorQuarticRootTensor432 N x z.2 z.1.1 z.1.2 q| *
          rawTopNativePriorTensorWeight432 (M:=M) L ρ x q else 0):=by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro x _
      apply Finset.sum_congr rfl;intro q _
      split <;> first | ac_rfl | simp only [mul_zero,zero_mul]
    rw [he]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have h:=rawTopNativeRootPinCoverSum432 F w (fun z=>C*a z) hw (ha.mul_left C)
    (fun z=>mul_nonneg hC (by unfold a;positivity)) hRoot hPin
  rw [tsum_mul_left] at h
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3PriorQuarticTensorMass432
