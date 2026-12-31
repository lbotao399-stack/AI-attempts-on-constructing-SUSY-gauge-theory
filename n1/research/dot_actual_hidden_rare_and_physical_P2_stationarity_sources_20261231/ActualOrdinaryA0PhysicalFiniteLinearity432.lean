import ActualOrdinaryA0PhysicalMeshRead432

/-! Actual cover A0 linearity on arbitrary finite physical
coarse fields, including exact real→complexification. Full
absolute kernel from actual admitted history, not artificial
finite keep or selected covariance. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def ActualFlagshipBareA0CoverAbs432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(N:ℕ+):Prop:=
  ∀x:Paper.Lattice N,∀i j:Fin 4,Summable (fun z:LiftVector=>|actualFlagshipBareA0Kernel432 steps step x z i j|)

theorem actualFlagshipBareA0CoverAbsFromHistory432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualFlagshipBareA0CoverAbs432 steps step N:=by
  intro x i j
  let p:ActualPhysicalClosedMomentum432:=⟨0,by
    intro k; simp [Real.pi_pos.le]⟩
  exact (actualFlagshipBareA0CoverFourier432 steps step hL hOdd hκ hL' hOdd' hJ hκ'
    x i j p).1

theorem actualFlagshipBareA0RealTermsSummable432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (h:ActualFlagshipBareA0CoverAbs432 steps step N)
    (B:FirstStationaryPotential M)(e:ActualStationaryLink N×Fin 3):
    Summable (fun z:LiftVector=>∑j:Fin 4,actualFlagshipBareA0Kernel432 steps step e.1.1 z e.1.2 j*
      B ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,j),e.2)):=by
  let D:=∑p:ActualStationaryLink M×Fin 3,|B p|
  have hD (p:ActualStationaryLink M×Fin 3):|B p|≤D:=
    Finset.single_le_sum (fun q _=>abs_nonneg (B q)) (Finset.mem_univ p)
  apply summable_sum
  intro j _
  apply Summable.of_norm_bounded ((h e.1.1 e.1.2 j).mul_right D)
  intro z
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)

theorem actualFlagshipBareA0ComplexTermsSummable432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (h:ActualFlagshipBareA0CoverAbs432 steps step N)
    (B:ActualStationaryLink M×Fin 3→ℂ)(e:ActualStationaryLink N×Fin 3):
    Summable (fun z:LiftVector=>∑j:Fin 4,(actualFlagshipBareA0Kernel432 steps step e.1.1 z e.1.2 j:ℂ)*
      B ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,j),e.2)):=by
  let D:=∑p:ActualStationaryLink M×Fin 3,‖B p‖
  have hD (p:ActualStationaryLink M×Fin 3):‖B p‖≤D:=
    Finset.single_le_sum (fun q _=>norm_nonneg (B q)) (Finset.mem_univ p)
  apply summable_sum
  intro j _
  apply Summable.of_norm_bounded ((h e.1.1 e.1.2 j).mul_right D)
  intro z
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)

theorem actualFlagshipBareA0RealComplexRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (h:ActualFlagshipBareA0CoverAbs432 steps step N)
    (B:FirstStationaryPotential M)(e:ActualStationaryLink N×Fin 3):
    actualFlagshipBareComplexA0432 steps step (fun p=>(B p:ℂ)) e=
      (actualFlagshipBareA0432 steps step B e:ℂ):=by
  have hs:=(actualFlagshipBareA0RealTermsSummable432 steps step h B e)
  have he:=Complex.ofRealCLM.map_tsum hs
  simpa [actualFlagshipBareComplexA0432,actualFlagshipBareA0432,Complex.ofRealCLM_apply,map_sum,map_mul] using he.symm

theorem actualFlagshipBareA0ComplexFiniteCombination432 {K:Type}[Fintype K]
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (h:ActualFlagshipBareA0CoverAbs432 steps step N)
    (a:K→ℂ)(B:K→ActualStationaryLink M×Fin 3→ℂ):
    actualFlagshipBareComplexA0432 steps step (fun p=>∑j:K,a j*B j p)=
      fun e=>∑j:K,a j*actualFlagshipBareComplexA0432 steps step (B j) e:=by
  funext e
  unfold actualFlagshipBareComplexA0432
  have he (z:LiftVector):
    (∑i:Fin 4,(actualFlagshipBareA0Kernel432 steps step e.1.1 z e.1.2 i:ℂ)*
      (∑j:K,a j*B j ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,i),e.2)))=
    ∑j:K,a j*(∑i:Fin 4,(actualFlagshipBareA0Kernel432 steps step e.1.1 z e.1.2 i:ℂ)*
      B j ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,i),e.2)):=by
    simp_rw [Finset.mul_sum,mul_assoc,mul_left_comm]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
  simp_rw [he]
  rw [tsum_sum]
  · simp_rw [tsum_mul_left]
  · intro j _
    exact (actualFlagshipBareA0ComplexTermsSummable432 steps step h (B j) e).mul_left (a j)

def ActualCompoundA0CoverAbs432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(N:ℕ+):Prop:=
  ∀x:Paper.Lattice N,∀i j:Fin 4,Summable (fun z:LiftVector=>|actualOrdinaryStationaryA0Kernel steps step x z i j|)

theorem actualCompoundA0CoverAbsFromHistory432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualCompoundA0CoverAbs432 steps step N:=by
  intro x i j
  let p:ActualPhysicalClosedMomentum432:=⟨0,by
    intro k; simp [Real.pi_pos.le]⟩
  exact (actualCompoundA0CoverFourier432 steps step hL hOdd hκ hL' hOdd' hJ hκ'
    x i j p).1

theorem actualCompoundA0RealTermsSummable432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (h:ActualCompoundA0CoverAbs432 steps step N)
    (B:FirstStationaryPotential M)(e:ActualStationaryLink N×Fin 3):
    Summable (fun z:LiftVector=>∑j:Fin 4,actualOrdinaryStationaryA0Kernel steps step e.1.1 z e.1.2 j*
      B ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,j),e.2)):=by
  let D:=∑p:ActualStationaryLink M×Fin 3,|B p|
  have hD (p:ActualStationaryLink M×Fin 3):|B p|≤D:=
    Finset.single_le_sum (fun q _=>abs_nonneg (B q)) (Finset.mem_univ p)
  apply summable_sum
  intro j _
  apply Summable.of_norm_bounded ((h e.1.1 e.1.2 j).mul_right D)
  intro z
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)

theorem actualCompoundA0ComplexTermsSummable432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (h:ActualCompoundA0CoverAbs432 steps step N)
    (B:ActualStationaryLink M×Fin 3→ℂ)(e:ActualStationaryLink N×Fin 3):
    Summable (fun z:LiftVector=>∑j:Fin 4,(actualOrdinaryStationaryA0Kernel steps step e.1.1 z e.1.2 j:ℂ)*
      B ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,j),e.2)):=by
  let D:=∑p:ActualStationaryLink M×Fin 3,‖B p‖
  have hD (p:ActualStationaryLink M×Fin 3):‖B p‖≤D:=
    Finset.single_le_sum (fun q _=>norm_nonneg (B q)) (Finset.mem_univ p)
  apply summable_sum
  intro j _
  apply Summable.of_norm_bounded ((h e.1.1 e.1.2 j).mul_right D)
  intro z
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)

theorem actualCompoundA0RealComplexRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (h:ActualCompoundA0CoverAbs432 steps step N)
    (B:FirstStationaryPotential M)(e:ActualStationaryLink N×Fin 3):
    actualCompoundComplexA0432 steps step (fun p=>(B p:ℂ)) e=
      (actualOrdinaryStationaryA0 steps step B e:ℂ):=by
  have hs:=(actualCompoundA0RealTermsSummable432 steps step h B e)
  have he:=Complex.ofRealCLM.map_tsum hs
  simpa [actualCompoundComplexA0432,actualOrdinaryStationaryA0,Complex.ofRealCLM_apply,map_sum,map_mul] using he.symm

theorem actualCompoundA0ComplexFiniteCombination432 {K:Type}[Fintype K]
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (h:ActualCompoundA0CoverAbs432 steps step N)
    (a:K→ℂ)(B:K→ActualStationaryLink M×Fin 3→ℂ):
    actualCompoundComplexA0432 steps step (fun p=>∑j:K,a j*B j p)=
      fun e=>∑j:K,a j*actualCompoundComplexA0432 steps step (B j) e:=by
  funext e
  unfold actualCompoundComplexA0432
  have he (z:LiftVector):
    (∑i:Fin 4,(actualOrdinaryStationaryA0Kernel steps step e.1.1 z e.1.2 i:ℂ)*
      (∑j:K,a j*B j ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,i),e.2)))=
    ∑j:K,a j*(∑i:Fin 4,(actualOrdinaryStationaryA0Kernel steps step e.1.1 z e.1.2 i:ℂ)*
      B j ((actualOrdinaryStationaryCoarseShift step.L e.1.1 z,i),e.2)):=by
    simp_rw [Finset.mul_sum,mul_assoc,mul_left_comm]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
  simp_rw [he]
  rw [tsum_sum]
  · simp_rw [tsum_mul_left]
  · intro j _
    exact (actualCompoundA0ComplexTermsSummable432 steps step h (B j) e).mul_left (a j)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0ComplexFiniteCombination432
#print axioms Step17Source.Occupied.Marked.actualCompoundA0ComplexFiniteCombination432
