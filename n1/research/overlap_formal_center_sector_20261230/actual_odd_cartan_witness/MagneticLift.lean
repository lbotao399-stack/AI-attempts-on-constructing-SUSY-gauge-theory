import LiftTest
import Flux

/-! Signed upper-triangular lift in the coordinate order 01,02,03,12,13,23. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open CenterFlux

def upperM (l : Label) : Axis → Axis → ℤ :=
  let (a,b,c,d,e,f) := l
  ![![0, bit a, liftSign (!(a && f)) b, liftSign ((a && f) ^^ (b && e)) c],
    ![0,0,bit d,bit e], ![0,0,0,bit f], ![0,0,0,0]]

def fluxM (l : Label) (i j : Axis) : ℤ := upperM l i j - upperM l j i

def integralPf (l : Label) : ℤ :=
  let m := fluxM l
  CenterFlux.pf (m 0 1) (m 0 2) (m 0 3) (m 1 2) (m 1 3) (m 2 3)

theorem integralPf_eq (l : Label) : integralPf l = bit (fluxParity l) := by
  obtain ⟨a,b,c,d,e,f⟩ := l
  simpa [integralPf,fluxM,upperM,fluxParity] using (integralLift a b c d e f).2.2

theorem flux_skew (l : Label) (i j : Axis) : fluxM l j i = -fluxM l i j := by
  simp only [fluxM,neg_sub]

theorem flux_sign (l : Label) (i j : Axis) :
    if form l i j then (fluxM l i j = 1 ∨ fluxM l i j = -1) else fluxM l i j = 0 := by
  obtain ⟨a,b,c,d,e,f⟩ := l
  fin_cases i <;> fin_cases j <;> simp [form,fluxM,upperM,liftSign,bit] <;>
    split_ifs <;> simp_all

theorem upperM_zero (l : Label) (i j : Axis) (h : j ≤ i) : upperM l i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

theorem flux_bound (l : Label) (i j : Axis) : |(fluxM l i j : ℝ)| ≤ 1 := by
  have h := flux_sign l i j
  split at h
  · rcases h with eq|eq <;> simp [eq]
  simp [h]

theorem upperM_bound (l : Label) (i j : Axis) : |(upperM l i j : ℝ)| ≤ 1 := by
  rcases le_total i j with le|le
  · simpa [fluxM,upperM_zero l j i le] using flux_bound l i j
  simp [upperM_zero l i j le]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem odd_label_count :
    (Finset.univ.filter (fun l => fluxParity l = true)).card = 28 := by
  decide +kernel

#print axioms integralPf_eq
#print axioms flux_skew
#print axioms flux_sign
#print axioms upperM_zero
#print axioms flux_bound
#print axioms upperM_bound
#print axioms odd_label_count
end Actual1655.EvenFlux
