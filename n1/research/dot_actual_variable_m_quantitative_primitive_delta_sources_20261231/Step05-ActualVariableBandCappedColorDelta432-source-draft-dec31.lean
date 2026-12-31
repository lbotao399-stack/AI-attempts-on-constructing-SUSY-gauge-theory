import Step05ActualPaperTransportDelta432
import Step05ActualRadialCapBlockBinding432
import Mathlib.Tactic

/-! The literal variable-m joined/canonical color square correction
has a quantitative perturbation price in full color operator norm.
Only its actual two route read lists enter. No absolute pre-subtraction. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open XuGap.ActualNativeAdjointPathLipschitz851
variable {N:ℕ+}

theorem actualBandColorVectorNormLe432 (A:Matrix (Fin 3) (Fin 3) ℂ):
    ‖actualBandColorVector432 A‖≤3*‖A‖:=by
  have hn:‖actualBandColorVector432 A‖^2≤9*‖A‖^2:=by
    rw [actualBandColorVectorSq432]
    unfold actualBandColorHSsq
    calc
      _≤∑i:Fin 3,∑j:Fin 3,‖A‖^2:=Finset.sum_le_sum
        (fun i _=>Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ (norm_nonneg _) (matrixEntryL2Bound A i j) 2))
      _=9*‖A‖^2:=by norm_num
  nlinarith [norm_nonneg (actualBandColorVector432 A),norm_nonneg A]

theorem actualBandColorOpEntryLe432 (A:Matrix (Fin 3) (Fin 3) ℂ)
    (r:ℝ)(hr:0≤r)(h:∀a b,‖A a b‖≤r):‖A‖≤3*r:=by
  exact YM.CF.Branch.schur (fun _ _=>r) A (3*r) (by positivity)
    h (by intro i; simp) (by intro j; simp)

theorem actualBandColorDifferenceDelta432 (U V:Paper.GaugeField N)(x:Paper.Lattice N)
    (p:ActualOccupiedTwoBandPaths)(ε:ℝ)(hε:0≤ε)
    (hJ:∀e∈actualOccupiedPaperReadList x (actualBandJoinedRoute p),
      ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε)
    (hC:∀e∈actualOccupiedPaperReadList x (actualBandComparisonRoute p),
      ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε):
    ‖actualBandColorDifference U x p-actualBandColorDifference V x p‖≤
      ((actualBandJoinedRoute p).length+(actualBandComparisonRoute p).length:ℕ)*ε:=by
  let J:=fun W=>Paper.adjoint (actualOccupiedPaperTransport W x (actualBandJoinedRoute p))
  let C:=fun W=>Paper.adjoint (actualOccupiedPaperTransport W x (actualBandComparisonRoute p))
  have he:actualBandColorDifference U x p-actualBandColorDifference V x p=
    (J U-J V)-(C U-C V):=by unfold actualBandColorDifference J C; abel
  rw [he]
  exact (norm_sub_le _ _).trans
    ((add_le_add (actualOccupiedPaperTransportDelta432 U V x _ ε hε hJ)
      (actualOccupiedPaperTransportDelta432 U V x _ ε hε hC)).trans_eq (by push_cast;ring))

theorem actualBandCappedColorOpDelta432:
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+)(U V:Paper.GaugeField N)(x:Paper.Lattice N)
      (p:ActualOccupiedTwoBandPaths)(η K ε:ℝ),0<η→0<K→0≤ε→
      (∀e∈actualOccupiedPaperReadList x (actualBandJoinedRoute p),
        ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε)→
      (∀e∈actualOccupiedPaperReadList x (actualBandComparisonRoute p),
        ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε)→
      ‖actualBandCappedDifference U x η K p-actualBandCappedDifference V x η K p‖≤
        C*((actualBandJoinedRoute p).length+(actualBandComparisonRoute p).length:ℕ)*ε:=by
  obtain ⟨C,hC,hentry⟩:=actualBandCappedDifferenceEntryDelta432
  refine ⟨9*C,by positivity,?_⟩
  intro N U V x p η K ε hη hK hε hJ hP
  let D:=actualBandColorDifference U x p-actualBandColorDifference V x p
  let d:ℝ:=((actualBandJoinedRoute p).length+(actualBandComparisonRoute p).length:ℕ)*ε
  have hD:‖D‖≤d:=actualBandColorDifferenceDelta432 U V x p ε hε hJ hP
  have hv:= (actualBandColorVectorNormLe432 D).trans (mul_le_mul_of_nonneg_left hD (by norm_num: (0:ℝ)≤3))
  have hentry' :∀a b,‖(actualBandCappedDifference U x η K p-actualBandCappedDifference V x η K p) a b‖≤C*(3*d):=by
    intro a b
    exact (hentry N U V x η K p a b hη hK).trans (mul_le_mul_of_nonneg_left hv hC)
  exact (actualBandColorOpEntryLe432 _ _ (by dsimp [d];positivity) hentry').trans_eq (by dsimp [d];ring)

theorem actualFirstVariableBandBlockErrorCoeffDelta432:
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+)(W:ℕ)(hW:0<W)(m:ℕ)
      (U V:Paper.GaugeField N)(cut:Paper.Lattice N)(η K ε:ℝ)
      (x y:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4),0<η→0<K→0≤ε→
      (∀e∈actualOccupiedPaperReadList x.1 (actualBandJoinedRoute p.1),
        ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε)→
      (∀e∈actualOccupiedPaperReadList x.1 (actualBandComparisonRoute p.1),
        ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε)→
      ‖actualFirstVariableBandBlockErrorCoeff W hW m U cut η K x y p-
        actualFirstVariableBandBlockErrorCoeff W hW m V cut η K x y p‖≤
      ‖actualFirstVariableOccupiedSpinFourier W hW m p.1.1.1 x.2 p.2*
        actualFirstVariableOccupiedSpinFourier W hW m p.1.2.1 p.2 y.2/(24:ℂ)^2‖*
        (C*((actualBandJoinedRoute p.1).length+(actualBandComparisonRoute p.1).length:ℕ)*ε):=by
  obtain ⟨C,hC,hcap⟩:=actualBandCappedColorOpDelta432
  refine ⟨C,hC,?_⟩
  intro N W hW m U V cut η K ε x y p hη hK hε hJ hP
  unfold actualFirstVariableBandBlockErrorCoeff
  split_ifs with h
  · rw [←smul_sub,norm_smul,norm_mul,actualOccupiedPaperAPNorm432,mul_one]
    exact mul_le_mul_of_nonneg_left (hcap N U V x.1 p.1 η K ε hη hK hε hJ hP) (norm_nonneg _)
  · simp only [sub_self,norm_zero];positivity

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBandCappedColorOpDelta432
#print axioms Step17Source.Occupied.Marked.actualFirstVariableBandBlockErrorCoeffDelta432
