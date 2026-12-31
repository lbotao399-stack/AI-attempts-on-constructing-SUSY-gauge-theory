import ActualFlagshipBareDirectPhysicalRowRead432

/-! True bare physical direct rows commute with finite physical
linear combinations. Absolute *actual* ell cover bounds justify
the one infinite sum interchange. This gives exact physical
sesquilinear pairing of arbitrary finite mode combinations. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

theorem actualFlagshipBareComplexEllTermSummable432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (F:Paper.Lattice N×HistTwo×Fin 3→ℂ)(e:Paper.Lattice N×HistTwo×Fin 3):
    Summable (fun z:LiftVector=>∑q:HistTwo,
      (actualFlagshipBareEllCoeff432 steps row z e.2.1 q:ℂ)*
        F (actualOrdinaryPeriodicLift e.1 z,q,e.2.2)):=by
  let B:=∑p:Paper.Lattice N×HistTwo×Fin 3,‖F p‖
  have hB (p:Paper.Lattice N×HistTwo×Fin 3):‖F p‖≤B:=
    Finset.single_le_sum (fun q _=>norm_nonneg (F q)) (Finset.mem_univ p)
  apply summable_sum
  intro q _
  apply Summable.of_norm_bounded ((hAbs e.2.1 q).mul_right B)
  intro z
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

theorem actualFlagshipBareComplexEll0FiniteCombination432 {K:Type}[Fintype K]
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (w:K→ℂ)(F:K→Paper.Lattice N×HistTwo×Fin 3→ℂ)(e:Paper.Lattice N×HistTwo×Fin 3):
    actualFlagshipBareComplexEll0432 steps row (fun i=>∑j:K,w j*F j i) e=
      ∑j:K,w j*actualFlagshipBareComplexEll0432 steps row (F j) e:=by
  unfold actualFlagshipBareComplexEll0432
  have hs(z:LiftVector):
      (∑q:HistTwo,(actualFlagshipBareEllCoeff432 steps row z e.2.1 q:ℂ)*
        (∑j:K,w j*F j (actualOrdinaryPeriodicLift e.1 z,q,e.2.2)))=
      ∑j:K,w j*(∑q:HistTwo,(actualFlagshipBareEllCoeff432 steps row z e.2.1 q:ℂ)*
        F j (actualOrdinaryPeriodicLift e.1 z,q,e.2.2)):=by
    simp_rw [Finset.mul_sum,mul_assoc,mul_left_comm]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
  simp_rw [hs]
  rw [tsum_sum]
  · simp_rw [tsum_mul_left]
  · intro j _
    exact (actualFlagshipBareComplexEllTermSummable432 steps row hAbs (F j) e).mul_left (w j)

theorem actualOrdinaryComplexF1FiniteCombination432 {K:Type}[Fintype K]
    (w:K→ℂ)(A:K→actualPhysicalComplexPotential432 N)(e:Paper.Lattice N×HistTwo×Fin 3):
    actualOrdinaryComplexF1432 (fun x=>∑j:K,w j*A j x) e=
      ∑j:K,w j*actualOrdinaryComplexF1432 (A j) e:=by
  unfold actualOrdinaryComplexF1432
  simp_rw [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem actualOrdinaryComplexSignedFiniteCombination432 {K:Type}[Fintype K]
    (center:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel)
    (w:K→ℂ)(A:K→actualPhysicalComplexPotential432 N):
    actualOrdinaryComplexSignedPotential432 center h (fun x=>∑j:K,w j*A j x)=
      fun e=>∑j:K,w j*actualOrdinaryComplexSignedPotential432 center h (A j) e:=by
  funext e
  unfold actualOrdinaryComplexSignedPotential432
  by_cases hi:h.2 e.1.2
  · simp [hi]
  · simp [hi,Finset.sum_neg_distrib]

theorem actualFlagshipBareDirectRowFiniteCombination432 {K:Type}[Fintype K]
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (center:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel)
    (w:K→ℂ)(A:K→actualPhysicalComplexPotential432 N)(x:Paper.Lattice N)(r:HistDoubledTwo)(c:Fin 3):
    actualFlagshipBareComplexDirectRow432 steps row center h (fun i=>∑j:K,w j*A j i) x r c=
      ∑j:K,w j*actualFlagshipBareComplexDirectRow432 steps row center h (A j) x r c:=by
  unfold actualFlagshipBareComplexDirectRow432
  rw [actualOrdinaryComplexSignedFiniteCombination432]
  have he:actualOrdinaryComplexF1432 (fun e=>∑j:K,w j*actualOrdinaryComplexSignedPotential432 center h (A j) e)=
      fun e=>∑j:K,w j*actualOrdinaryComplexF1432 (actualOrdinaryComplexSignedPotential432 center h (A j)) e:=by
    funext e
    exact actualOrdinaryComplexF1FiniteCombination432 w _ e
  rw [he]
  cases r with
  | inl f=>
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _;ring
  | inr f=>
    rw [actualFlagshipBareComplexEll0FiniteCombination432 steps row hAbs]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _;ring

theorem actualFlagshipBareDirectPhysicalPairFiniteCombination432 {K R:Type}[Fintype K][Fintype R]
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (center:Paper.Lattice N)(w:K→ℂ)(z:R→ℂ)
    (A:K→actualPhysicalComplexPotential432 N)(B:R→actualPhysicalComplexPotential432 N):
    actualFlagshipBareDirectPhysicalPair432 steps row center
      (fun x=>∑j:K,w j*A j x) (fun x=>∑j:R,z j*B j x)=
      ∑i:K,∑j:R,star (w i)*z j*actualFlagshipBareDirectPhysicalPair432 steps row center (A i) (B j):=by
  unfold actualFlagshipBareDirectPhysicalPair432
  simp_rw [actualFlagshipBareDirectRowFiniteCombination432 steps row hAbs,
    map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  -- Pure finite interchange. Each selected physical signed row is kept once.
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro r _
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareDirectPhysicalPairFiniteCombination432
