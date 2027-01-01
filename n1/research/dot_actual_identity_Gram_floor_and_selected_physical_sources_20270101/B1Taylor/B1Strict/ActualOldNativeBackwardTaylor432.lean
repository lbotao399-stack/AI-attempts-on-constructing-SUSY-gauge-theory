import ActualOldNativePhysicalLineNewton432

/-! An exact backward finite difference is the positive ordered
difference at the corresponding predecessor, with parity sign.
This closes both orientations without discarding that sign. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851

theorem actualOldNatOrderedDifferenceOuter432(k:ℕ)(f:ℕ→ℝ)(n:ℕ):
    actualOldNatOrderedDifference432 (k+1) f n=
      actualOldNatOrderedDifference432 k f (n+1)-actualOldNatOrderedDifference432 k f n:=by
  induction k generalizing f n with
  | zero=>rfl
  | succ k ih=>exact ih (actualOldNatDifference432 f) n

def actualOldNativeBackwardLiftLine432(r:LiftVector)(μ:Fin 4)(n:ℕ):LiftVector:=
  r-Pi.single μ (n:ℤ)

theorem actualOldNativeBackwardLiftShift432(r:LiftVector)(μ:Fin 4)(n:ℕ):
    actualOldFineShift432 μ (actualOldNativeBackwardLiftLine432 r μ (n+1))=
      actualOldNativeBackwardLiftLine432 r μ n:=by
  funext i
  by_cases h:i=μ
  · subst i; simp [actualOldNativeBackwardLiftLine432,actualOldFineShift432];ring_nf
  · simp [actualOldNativeBackwardLiftLine432,actualOldFineShift432,Pi.single_eq_of_ne h]

def actualOldNativeLiftRealDifference432 (μ:Fin 4)(f:LiftVector→ℝ)(r:LiftVector):ℝ:=
  f (actualOldFineShift432 μ r)-f r

def actualOldNativeLiftRealOrdered432(μ:Fin 4):ℕ→(LiftVector→ℝ)→LiftVector→ℝ
  | 0,f=>f
  | k+1,f=>actualOldNativeLiftRealDifference432 μ (actualOldNativeLiftRealOrdered432 μ k f)

theorem actualOldNativeLiftForwardRead432(f:LiftVector→ℝ)(r:LiftVector)(μ:Fin 4)(k n:ℕ):
    actualOldNatOrderedDifference432 k (fun n=>f (actualOldNativeLiftLine432 r μ n)) n=
      actualOldNativeLiftRealOrdered432 μ k f (actualOldNativeLiftLine432 r μ n):=by
  induction k generalizing n with
  | zero=>rfl
  | succ k ih=>
    rw [actualOldNatOrderedDifferenceOuter432,ih,ih,actualOldNativeLiftLineSucc432]
    rfl

theorem actualOldNativeLiftBackwardRead432(f:LiftVector→ℝ)(r:LiftVector)(μ:Fin 4)(k n:ℕ):
    actualOldNatOrderedDifference432 k (fun n=>f (actualOldNativeBackwardLiftLine432 r μ n)) n=
      (-1:ℝ)^k*actualOldNativeLiftRealOrdered432 μ k f (actualOldNativeBackwardLiftLine432 r μ (n+k)):=by
  induction k generalizing n with
  | zero=>simp [actualOldNatOrderedDifference432,actualOldNativeLiftRealOrdered432]
  | succ k ih=>
    rw [actualOldNatOrderedDifferenceOuter432,ih,ih,actualOldNativeLiftRealOrdered432,
      actualOldNativeLiftRealDifference432,pow_succ]
    have h1:n+1+k=n+(k+1):=by omega
    have h2:n+(k+1)=n+k+1:=by omega
    rw [h1,h2,actualOldNativeBackwardLiftShift432]
    ring

theorem actualOldNativeBackwardNewton432(f:LiftVector→ℝ)(r:LiftVector)(μ:Fin 4)(P n:ℕ)(B:ℝ)
    (hB:0≤B)
    (hD:∀i≤n, |actualOldNativeLiftRealOrdered432 μ P f
      (actualOldNativeBackwardLiftLine432 r μ (i+P))|≤B):
    let g:=fun i=>f (actualOldNativeBackwardLiftLine432 r μ i)
    |g n-actualOldNatNewtonPoly432 P g n|≤B*(n:ℝ)^P:=by
  intro g
  apply actualOldNatNewtonRemainder432 P g n B hB
  intro i hi
  rw [actualOldNativeLiftBackwardRead432,abs_mul,abs_pow]
  simpa using hD i hi

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiftBackwardRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBackwardNewton432
