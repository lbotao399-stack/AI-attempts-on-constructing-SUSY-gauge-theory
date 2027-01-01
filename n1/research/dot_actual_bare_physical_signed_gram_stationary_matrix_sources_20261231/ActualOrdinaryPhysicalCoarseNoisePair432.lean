import ActualOrdinaryPhysicalCoarseNoiseMesh432

/-! Actual coarse weak-noise pair across the complete physical
coarse DFT. Source residual includes prescribed coarse B once;
test uses homogeneous Q1 A−dχ. The physical volume is M^4,
not multiplied by a fictitious fine alias count. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualPhysicalCoarseWaveInner432 (M:ℕ+)(a b:HistAlias M.val):
    (∑y:Paper.Lattice M,star (actualPhysicalCoarseWave432 M a y)*
      actualPhysicalCoarseWave432 M b y)=if a=b then (M.val:ℂ)^4 else 0:=by
  by_cases h:a=b
  · subst b
    rw [if_pos rfl]
    simp_rw [mul_comm (star (actualPhysicalCoarseWave432 M a _))]
    exact actualA0CoarseWaveNormInner432 (actualPhysicalCenteredMeshIndex432 M a)
  · rw [if_neg h]
    have hsum:=actualPhysicalDFTRowInner432 M b a
    rw [if_neg (Ne.symm h)] at hsum
    have hFactor (d:HistAlias M.val)(y:Paper.Lattice M):
        actualPhysicalDFTWave432 M d y=
          actualA0CoarseModePhase432 M d*actualPhysicalCoarseWave432 M d y:=by
      unfold actualPhysicalDFTWave432 actualA0CoarseModePhase432 actualPhysicalCoarseWave432
      exact actualPhysicalMeshWaveCenterShift432 M (actualPhysicalCenteredMeshIndex432 M d)
        (((M.val-1)/2:ℕ):ℤ) 0 y
    have hprod:
      (star (actualA0CoarseModePhase432 M a)*actualA0CoarseModePhase432 M b)*
        (∑y:Paper.Lattice M,star (actualPhysicalCoarseWave432 M a y)*actualPhysicalCoarseWave432 M b y)=0:=by
      rw [Finset.mul_sum]
      simp_rw [hFactor,map_mul] at hsum
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro y _
      ring
    exact (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (star_ne_zero.mpr (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))

theorem actualPhysicalCoarseModePair432 (U V:HistAlias M.val→ℂ):
    (∑y:Paper.Lattice M,
      star (∑a:HistAlias M.val,actualPhysicalCoarseWave432 M a y*U a)*
        (∑b:HistAlias M.val,actualPhysicalCoarseWave432 M b y*V b))=
      (M.val:ℂ)^4*∑a:HistAlias M.val,star (U a)*V a:=by
  simp_rw [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑a:HistAlias M.val,∑b:HistAlias M.val,
    star (U a)*V b*(∑y:Paper.Lattice M,star (actualPhysicalCoarseWave432 M a y)*
      actualPhysicalCoarseWave432 M b y)
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  · simp_rw [actualPhysicalCoarseWaveInner432,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

def actualOrdinaryPhysicalComplexNoisePair432
    (step:ActualOrdinaryHistoryStep)(data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)
    (A V:actualPhysicalComplexPotential432 N)(X Y:ActualPhysicalComplexCoarseFrame432 M)
    (B:actualPhysicalComplexPotential432 M):ℂ:=
  (step.κ:ℂ)*∑e:ActualStationaryLink M×Fin 3,
    star (actualOrdinaryComplexZ1432 step data cutF A X e)*
      (actualOrdinaryComplexZ1432 step data cutF V Y e-B e)

theorem actualOrdinaryPhysicalCoarseNoisePairOnModes432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (U V:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)
    (X Y:HistAlias M.val→Fin 3→ℂ)(B:HistAlias M.val→Fin 4×Fin 3→ℂ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryPhysicalComplexNoisePair432 step data cutF
      (actualPhysicalFineModeSum432 step U) (actualPhysicalFineModeSum432 step V)
      (actualPhysicalCoarseFrameModeSum432 X) (actualPhysicalCoarseFrameModeSum432 Y)
      (actualPhysicalCoarsePotentialModeSum432 B)=
      (M.val:ℂ)^4*(step.κ:ℂ)*
        ∑a:HistAlias M.val,∑c:Fin 3,∑i:Fin 4,
          star (actualPhysicalCoarseResidualAmplitude432 step U X a i c)*
            (actualPhysicalCoarseResidualAmplitude432 step V Y a i c-B a (i,c)):=by
  dsimp only
  unfold actualOrdinaryPhysicalComplexNoisePair432 actualPhysicalCoarsePotentialModeSum432
  simp_rw [actualOrdinaryComplexZ1ModeSum432 step hNM cutC cutF lift r0 σ hcover,←Finset.sum_sub_distrib,
    ←mul_sub]
  simp only [ActualStationaryLink,Fintype.sum_prod_type]
  -- Put (i,c) outside the physical coarse sum y, apply exact orthogonality.
  have he:(∑y:Paper.Lattice M,∑i:Fin 4,∑c:Fin 3,
      star (∑a:HistAlias M.val,actualPhysicalCoarseWave432 M a y*
        actualPhysicalCoarseResidualAmplitude432 step U X a i c)*
      (∑a:HistAlias M.val,actualPhysicalCoarseWave432 M a y*
        (actualPhysicalCoarseResidualAmplitude432 step V Y a i c-B a (i,c))))=
      ∑i:Fin 4,∑c:Fin 3,∑y:Paper.Lattice M,
      star (∑a:HistAlias M.val,actualPhysicalCoarseWave432 M a y*
        actualPhysicalCoarseResidualAmplitude432 step U X a i c)*
      (∑a:HistAlias M.val,actualPhysicalCoarseWave432 M a y*
        (actualPhysicalCoarseResidualAmplitude432 step V Y a i c-B a (i,c))):=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [he]
  simp_rw [actualPhysicalCoarseModePair432]
  rw [←Finset.mul_sum,←Finset.mul_sum]
  have hsum:(∑i:Fin 4,∑c:Fin 3,∑a:HistAlias M.val,
      star (actualPhysicalCoarseResidualAmplitude432 step U X a i c)*
        (actualPhysicalCoarseResidualAmplitude432 step V Y a i c-B a (i,c)))=
      ∑a:HistAlias M.val,∑c:Fin 3,∑i:Fin 4,
        star (actualPhysicalCoarseResidualAmplitude432 step U X a i c)*
          (actualPhysicalCoarseResidualAmplitude432 step V Y a i c-B a (i,c)):=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
  rw [hsum]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryPhysicalCoarseNoisePairOnModes432
