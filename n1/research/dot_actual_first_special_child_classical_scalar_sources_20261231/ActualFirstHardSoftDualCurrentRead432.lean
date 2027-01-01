import ActualFirstHardTwoPhysicalMeshRead432
import ActualRegularHistorySeamMetric432

/-! Actual first hard/soft diagonal DUAL covariance, with the
same native pole split and finite Fourier factors. No independent
hard noise. The physical transverse minimization and root-frame
pairing are separate exact source suppliers; this file binds the
actual dual reads to the literal modified history. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHardTwoLineMesh432 (k:HistMomentum)(i:Fin 4):
    histLine 2 k i=1+Complex.exp (Complex.I*k i):=by
  simp [histLine,Fin.sum_univ_two]

/-- Exact hard alias covariance contracted with a physical current.
The external cell factor 1/16 comes from the actual 16 energy
source, and the additional 1/2 is the Legendre square. -/
theorem actualHardTwoDualCurrentRead432 (p:HistMomentum)(j:Fin 4→ℂ)
    (hs:histDelta (histScale 2 p)≠0):
    (1/32:ℂ)*(∑l:HistAlias 2,∑i:Fin 4,
      let k:=histAliasMomentum 2 p l
      star (j i)*(histLine 2 k i*histLine 2 (-k) i/histDelta k)*j i)=
    (1/2:ℂ)*∑i:Fin 4,star (j i)*actualHardTwoPoleSplit.Gmer p i*j i:=by
  let f:=fun (l:HistAlias 2)(i:Fin 4)=>
    let k:=histAliasMomentum 2 p l
    histLine 2 k i*histLine 2 (-k) i/histDelta k
  change (1/32:ℂ)*(∑l,∑i,star (j i)*f l i*j i)=_
  rw [Finset.sum_comm]
  simp_rw [actualHardTwoPoleFullCovariance432 p _ hs]
  let g:=fun i:Fin 4=>star (j i)*(∑l,f l i)*j i
  have hh (i:Fin 4):(∑l,star (j i)*f l i*j i)=g i:=by
    unfold g
    simp [Finset.mul_sum,Finset.sum_mul]
  simp_rw [hh]
  unfold g f
  simp_rw [div_eq_mul_inv]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Actual one-soft dual contraction, including ONE κ^-1 noise and
the physical L^-4 alias volume. The hard initial S is the literal
actualHardTwoPoleSplit, not the bare-only ordinary history. -/
theorem actualHardSoftDualCurrentRead432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(j:Fin 4→ℂ)
    (hs:actualHardTwoPoleSplit.s (histScale step.L p)≠0)(hκ:step.κ≠0):
    (1/(2*(step.L:ℂ)^4))*(∑l:HistAlias step.L,∑i:Fin 4,
      let k:=histAliasMomentum step.L p l
      star (j i)*(histFilter step.L step.J k i*
        histFilterStar step.L step.J k i*actualHardTwoPoleSplit.Gmer k i)*j i)+
    (1/(2*(step.κ:ℂ)))*(∑i:Fin 4,star (j i)*j i)=
    (1/2:ℂ)*∑i:Fin 4,star (j i)*
      (actualOrdinaryPoleStep actualHardTwoPoleSplit step).Gmer p i*j i:=by
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hk:(step.κ:ℂ)≠0:=by exact_mod_cast hκ
  let f:=fun (l:HistAlias step.L)(i:Fin 4)=>
    let k:=histAliasMomentum step.L p l
    histFilter step.L step.J k i*histFilterStar step.L step.J k i*
      actualHardTwoPoleSplit.Gmer k i
  change (1/(2*(step.L:ℂ)^4))*(∑l,∑i,star (j i)*f l i*j i)+
    (1/(2*(step.κ:ℂ)))*(∑i,star (j i)*j i)=_
  rw [Finset.sum_comm]
  simp_rw [actualOrdinaryGmerRecursion actualHardTwoPoleSplit step p _ hs hκ]
  have hh (i:Fin 4):(∑l,star (j i)*f l i*j i)=
      star (j i)*(∑l,f l i)*j i:=by
    simp [Finset.mul_sum,Finset.sum_mul]
  simp_rw [hh]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  field_simp [hL,hk] <;> ring

/-- A change from physical ROOTED predictor to the actually
centered straight Fourier read is legitimate ONLY in the
transverse pairing, given the true coarse gradient difference.
Do not replace the rooted noise at fixed B/V. -/
theorem actualFirstRootedCenteredTransversePair432 (p:HistMomentum)
    (j Qroot Qcent:Fin 4→ℂ)(c:ℂ)
    (hj:∑i:Fin 4,star (j i)*histQ p i=0)
    (hroot:∀i,Qroot i=Qcent i+histQ p i*c):
    (∑i:Fin 4,star (j i)*Qroot i)=∑i:Fin 4,star (j i)*Qcent i:=by
  simp_rw [hroot,mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul,hj,zero_mul,add_zero]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoDualCurrentRead432
#print axioms Step17Source.Occupied.HardTwo.actualHardSoftDualCurrentRead432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRootedCenteredTransversePair432
