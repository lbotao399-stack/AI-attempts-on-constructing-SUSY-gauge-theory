import LiftTest

/-! Conditional odd-sector conclusions at equal even sides.
The residue of the actual finite trace on the whole closed support of the
sheet representative is an external input. A Cartan example or a binary
period computation does not supply this input. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {N : Side}

/-- The integer witness is allowed to vary with the background. -/
def OddTraceLaw (β : ℝ) (l : Label) (e : Order N) : Prop :=
  ∀ U ∈ tsupport (gaugeDensity β (sheets (N:=N) (form l))),
    ∃ k : ℤ, (gamma e U * (1 - dir e U)).trace = (((2 + 4*k) : ℤ) : ℂ)

theorem odd_trace_sheet (β : ℝ) (l : Label) (e : Order N) (law : OddTraceLaw β l e) :
    ∀ U ∈ tsupport (gaugeDensity β (sheets (N:=N) (form l))), traceResidue e U 1 := by
  intro U hu
  obtain ⟨k,hk⟩ := law U hu
  exact ⟨k,by simpa only [Nat.cast_one,mul_one] using hk⟩

theorem odd_trace_transfer (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (e : Order N) (law : OddTraceLaw β l e) :
    ∀ U ∈ tsupport (gaugeDensity β b), traceResidue e U 1 := by
  obtain ⟨z,hz⟩ := to_sheet b l h
  intro U hu
  have hv := (change_support β b z U).mpr hu
  rw [hz] at hv
  exact (change_trace_residue e U (support_cap β b h.1 U hu) z 1).mp
    (odd_trace_sheet β l e law _ hv)

/-- The chiral trace equals the signed dimension difference. The two
chiral dimensions are even, so their sum has the same residue modulo four. -/
theorem odd_sheet_parity (β : ℝ) (l : Label) (n : ℕ) (even : N.val = 2*n)
    (e : Order N) (law : OddTraceLaw β l e) :
    ∀ U ∈ tsupport (gaugeDensity β (sheets (N:=N) (form l))),
      ∃ j : ℕ, kernelDim U 0 = 2*(1+2*j) := by
  intro U hu
  have cap := support_cap β _ (sheet_label N l).1 U hu
  obtain ⟨k,hk⟩ := law U hu
  rw [trace_index e U cap] at hk
  have dif : chiralDifference e U = 2 + 4*k := Int.cast_injective hk
  obtain ⟨a,ha⟩ := chiral_even e U cap n even 1
  obtain ⟨d,hd⟩ := chiral_even e U cap n even (-1)
  rw [chiralDifference] at dif
  rw [chiral_split e U cap]
  exact ⟨(a+d)/2,by omega⟩

theorem odd_parity (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (law : OddTraceLaw β l e) :
    ∀ U ∈ tsupport (gaugeDensity β b), ∃ j : ℕ, kernelDim U 0 = 2*(1+2*j) := by
  obtain ⟨z,hz⟩ := to_sheet b l h
  intro U hu
  have hv := (change_support β b z U).mpr hu
  rw [hz] at hv
  rw [← change_kernel U (support_cap β b h.1 U hu) z 0]
  exact odd_sheet_parity β l n even e law _ hv

theorem odd_floor (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (law : OddTraceLaw β l e) :
    ∀ U ∈ tsupport (gaugeDensity β b), 2 * 1 ≤ kernelDim U 0 := by
  intro U hu
  obtain ⟨j,hj⟩ := odd_parity β b l h n even e law U hu
  omega

/-- Only the undivided vacuum is tested here. No sign rule for insertions
is assumed. -/
theorem odd_vacuum_neg (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (law : OddTraceLaw β l e) :
    ∀ U ∈ tsupport (gaugeDensity β b), ∀ m : ℂ, vacuum e U (-m) = -vacuum e U m := by
  intro U hu m
  rw [residue_sign e U (support_cap β b h.1 U hu) n even 1 le_rfl
    (odd_trace_transfer β b l h e law U hu) m,pow_one,neg_one_mul]

theorem odd_zero_if_trace (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (law : OddTraceLaw β l e) :
    partition β b e 0 = 0 := by
  rw [← partition_eval β b h.1 n even e,← Polynomial.coeff_zero_eq_eval_zero]
  exact (residue_sector β b h.1 n even e 1 le_rfl
    (odd_trace_transfer β b l h e law)).1 0 (Or.inl (by decide))

#print axioms odd_trace_sheet
#print axioms odd_trace_transfer
#print axioms odd_sheet_parity
#print axioms odd_parity
#print axioms odd_floor
#print axioms odd_vacuum_neg
#print axioms odd_zero_if_trace
end Actual1655.EvenFlux
