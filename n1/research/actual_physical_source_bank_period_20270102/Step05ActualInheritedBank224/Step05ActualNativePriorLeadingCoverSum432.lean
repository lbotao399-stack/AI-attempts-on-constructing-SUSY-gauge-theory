import Step05ActualNativePriorLeadingCoverMass432
import Step05ActualNativeWeightedTensorTsum432

/-! Sum the actual inherited complete leading C3/C4 cover: weighted
root and pinned mass both survive all original lift and label sums.
No separate coefficient summability, period-dependent cardinal,
or omitted color/face channels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator
variable {A R S:Type}[Fintype R][Fintype S][DecidableEq S]

theorem rawTopNativeRootPinCoverSum432{k:ℕ}(f:A→R→(Fin k→S)→ℝ)(w:R→(Fin k→S)→ℝ)
    (B:A→ℝ)(hw:∀x q,1≤w x q)(hB:Summable B)(hB0:∀a,0≤B a)
    (hRoot:∀a x,∑q:Fin k→S,w x q*|f a x q|≤B a)
    (hPin:∀a s q0,(∑x:R,∑q:Fin k→S,if q s=q0 then w x q*|f a x q| else 0)≤B a):
    (∀x,∑q:Fin k→S,w x q*|∑'a,f a x q|≤∑'a,B a)∧
    (∀s q0,(∑x:R,∑q:Fin k→S,if q s=q0 then w x q*|∑'a,f a x q| else 0)≤∑'a,B a):=by
  classical
  have hAbs(x:R)(q:Fin k→S):Summable (fun a=>|f a x q|):=by
    apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ hB
    intro a
    calc
      _≤w x q*|f a x q|:=le_mul_of_one_le_left (abs_nonneg _) (hw x q)
      _≤∑u:Fin k→S,w x u*|f a x u|:=Finset.single_le_sum (f:=fun v:Fin k→S=>w x v*|f a x v|)
        (fun v _=>mul_nonneg (by linarith [hw x v]) (abs_nonneg _)) (Finset.mem_univ q)
      _≤_:=hRoot a x
  constructor
  · intro x
    exact rawTopNativeWeightedTensorTsum432 (fun a q=>f a x q) (w x) B
      (fun q=>by linarith [hw x q]) hB hB0 (hAbs x) (fun a=>hRoot a x)
  · intro s q0
    let W:=fun p:R×(Fin k→S)=>if p.2 s=q0 then w p.1 p.2 else 0
    let F:=fun a(p:R×(Fin k→S))=>f a p.1 p.2
    have h:=rawTopNativeWeightedTensorTsum432 F W B
      (fun p=>by unfold W;split <;> linarith [hw p.1 p.2]) hB hB0
      (fun p=>hAbs p.1 p.2) (fun a=>by rw [Fintype.sum_prod_type];simpa [F,W,ite_mul] using hPin a s q0)
    rw [Fintype.sum_prod_type] at h
    simpa [F,W,ite_mul] using h

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance priorSumMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Q"=>RawTopNativePhysicalJetSlot432 N.val
local notation "X"=>Site N.val

def rawTopNativeActualC3PriorLeadingTensor432(bank:RawTopDirectC3Bank432)(x:X)(q:Fin 3→Q):ℝ:=
  ∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),bank a.2 a.1.1 a.1.2*
    rawTopNativeC3PriorLeadingRootTensor432 N x a.2 a.1.1 a.1.2 q

def rawTopNativeActualC4PriorLeadingTensor432(bank:RawTopDirectC4Bank432)(x:X)(q:Fin 4→Q):ℝ:=
  ∑'a:RawTopActualC4Label432×(Fin 3→LiftVector),bank a.2 a.1.1 a.1.2*
    rawTopNativeC4PriorLeadingRootTensor432 N x a.2 a.1.1 a.1.2 q

def rawTopNativePriorTensorWeight432{k:ℕ}(L:ℕ)(ρ:ℝ)(x:X)(q:Fin k→Q):ℝ:=
  ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L (q t).1.1))

theorem rawTopNativePriorTensorWeightOne432{k:ℕ}(L:ℕ)(ρ:ℝ)(hρ:0≤ρ)(x:X)(q:Fin k→Q):
    1≤rawTopNativePriorTensorWeight432 (M:=M) L ρ x q:=by
  unfold rawTopNativePriorTensorWeight432
  calc
    (1:ℝ)=∏t:Fin k,(1:ℝ):=by simp
    _≤_:=Finset.prod_le_prod (fun _ _=>by norm_num) (fun _ _=>Real.one_le_exp (mul_nonneg hρ dist_nonneg))

theorem rawTopNativeActualC3PriorLeadingTensorMass432(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (bank:RawTopDirectC3Bank432)(hBank:rawTopActualC3PriorWeighted432 bank η):
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let B:=(rawTopNativePriorLeadingUniformLeafCap432 η)^3*
      (∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),|bank a.2 a.1.1 a.1.2| *
        Real.exp (η*(rawTopActualC3RouteLength432 a.2:ℝ)))
    (∀x:X,∑q:Fin 3→Q,rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*
      |rawTopNativeActualC3PriorLeadingTensor432 bank x q|≤B)∧
    (∀s:Fin 3,∀q0:Q,(∑x:X,∑q:Fin 3→Q,if q s=q0 then
      rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*|rawTopNativeActualC3PriorLeadingTensor432 bank x q| else 0)≤B):=by
  classical
  intro ρ B
  let I:=RawTopActualC3Label432×(Fin 2→LiftVector)
  let a:=fun z:I=>|bank z.2 z.1.1 z.1.2| *Real.exp (η*(rawTopActualC3RouteLength432 z.2:ℝ))
  let C:ℝ:=(rawTopNativePriorLeadingUniformLeafCap432 η)^3
  let F:=fun (z:I)(x:X)(q:Fin 3→Q)=>bank z.2 z.1.1 z.1.2*
    rawTopNativeC3PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q
  let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=M) (k:=3) L ρ
  have hC:0≤C:=pow_nonneg (rawTopNativePriorLeadingUniformLeafCapNonneg432 η hη) _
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
  have hRoot(z:I)(x:X):∑q:Fin 3→Q,w x q*|F z x q|≤C*a z:=by
    have h:=(rawTopNativeC3PriorLeadingCoverMass432 (N:=N) (M:=M) L hn η hη z.2 z.1.1 z.1.2).1 x
    unfold F w a C
    simp only [abs_mul]
    have he:(∑q:Fin 3→Q,rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*
      (|bank z.2 z.1.1 z.1.2| *|rawTopNativeC3PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q|))=
        |bank z.2 z.1.1 z.1.2| *(∑q:Fin 3→Q,|rawTopNativeC3PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q| *
          rawTopNativePriorTensorWeight432 (M:=M) L ρ x q):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro q _;ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have hPin(z:I)(s:Fin 3)(q0:Q):(∑x:X,∑q:Fin 3→Q,if q s=q0 then w x q*|F z x q| else 0)≤C*a z:=by
    have h:=(rawTopNativeC3PriorLeadingCoverMass432 (N:=N) (M:=M) L hn η hη z.2 z.1.1 z.1.2).2 s q0
    unfold F w a C
    simp only [abs_mul]
    have he:(∑x:X,∑q:Fin 3→Q,if q s=q0 then rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*
      (|bank z.2 z.1.1 z.1.2| *|rawTopNativeC3PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q|) else 0)=
        |bank z.2 z.1.1 z.1.2| *(∑x:X,∑q:Fin 3→Q,if q s=q0 then |rawTopNativeC3PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q| *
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
theorem rawTopNativeActualC4PriorLeadingTensorMass432(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (bank:RawTopDirectC4Bank432)(hBank:rawTopActualC4PriorWeighted432 bank η):
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let B:=(rawTopNativePriorLeadingUniformLeafCap432 η)^4*
      (∑'a:RawTopActualC4Label432×(Fin 3→LiftVector),|bank a.2 a.1.1 a.1.2| *
        Real.exp (η*(rawTopActualC4RouteLength432 a.2:ℝ)))
    (∀x:X,∑q:Fin 4→Q,rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*
      |rawTopNativeActualC4PriorLeadingTensor432 bank x q|≤B)∧
    (∀s:Fin 4,∀q0:Q,(∑x:X,∑q:Fin 4→Q,if q s=q0 then
      rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*|rawTopNativeActualC4PriorLeadingTensor432 bank x q| else 0)≤B):=by
  classical
  intro ρ B
  let I:=RawTopActualC4Label432×(Fin 3→LiftVector)
  let a:=fun z:I=>|bank z.2 z.1.1 z.1.2| *Real.exp (η*(rawTopActualC4RouteLength432 z.2:ℝ))
  let C:ℝ:=(rawTopNativePriorLeadingUniformLeafCap432 η)^4
  let F:=fun (z:I)(x:X)(q:Fin 4→Q)=>bank z.2 z.1.1 z.1.2*
    rawTopNativeC4PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q
  let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=M) (k:=4) L ρ
  have hC:0≤C:=pow_nonneg (rawTopNativePriorLeadingUniformLeafCapNonneg432 η hη) _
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
  have hRoot(z:I)(x:X):∑q:Fin 4→Q,w x q*|F z x q|≤C*a z:=by
    have h:=(rawTopNativeC4PriorLeadingCoverMass432 (N:=N) (M:=M) L hn η hη z.2 z.1.1 z.1.2).1 x
    unfold F w a C
    simp only [abs_mul]
    have he:(∑q:Fin 4→Q,rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*
      (|bank z.2 z.1.1 z.1.2| *|rawTopNativeC4PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q|))=
        |bank z.2 z.1.1 z.1.2| *(∑q:Fin 4→Q,|rawTopNativeC4PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q| *
          rawTopNativePriorTensorWeight432 (M:=M) L ρ x q):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro q _;ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have hPin(z:I)(s:Fin 4)(q0:Q):(∑x:X,∑q:Fin 4→Q,if q s=q0 then w x q*|F z x q| else 0)≤C*a z:=by
    have h:=(rawTopNativeC4PriorLeadingCoverMass432 (N:=N) (M:=M) L hn η hη z.2 z.1.1 z.1.2).2 s q0
    unfold F w a C
    simp only [abs_mul]
    have he:(∑x:X,∑q:Fin 4→Q,if q s=q0 then rawTopNativePriorTensorWeight432 (M:=M) L ρ x q*
      (|bank z.2 z.1.1 z.1.2| *|rawTopNativeC4PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q|) else 0)=
        |bank z.2 z.1.1 z.1.2| *(∑x:X,∑q:Fin 4→Q,if q s=q0 then |rawTopNativeC4PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 q| *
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
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3PriorLeadingTensorMass432

#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4PriorLeadingTensorMass432
