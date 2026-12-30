import Coefficients
import GaugeContact

/-! Real adjoint half-overlap on the closed gauge support. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open Actual1655 Contact1655 Majorana1655
open scoped Matrix
namespace Gauge1655

private theorem realMate {v : ℕ} (x : Fin v) (i : Fin 12) :
    ∃ j : Fin 12, ∃ t : ℂ, t*t = 1 ∧
      OnePartner (blockCharge false v) (slotAt x i) (slotAt x j) t ∧
      OnePartner (blockCharge false v) (slotAt x j) (slotAt x i) (-t) := by
  let j : Fin 12 := ⟨if i.val % 6 < 3 then i.val + 3 else i.val - 3, by split <;> omega⟩
  have c : i.val % 3 = j.val % 3 := by
    dsimp [j]
    split <;> omega
  have pair : ∃ t : ℂ, t*t = 1 ∧
      (∀ s, spinCharge (i.val / 3) s = if s = j.val / 3 then t else 0) ∧
      (∀ s, spinCharge (j.val / 3) s = if s = i.val / 3 then -t else 0) := by
    have cases4 : i.val / 3 = 0 ∧ j.val / 3 = 1 ∨ i.val / 3 = 1 ∧ j.val / 3 = 0 ∨
        i.val / 3 = 2 ∧ j.val / 3 = 3 ∨ i.val / 3 = 3 ∧ j.val / 3 = 2 := by
      dsimp [j]
      split <;> omega
    rcases cases4 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    · exact ⟨-1, by simp, spinRow0, by simpa using spin1⟩
    · exact ⟨1, by simp, spin1, spinRow0⟩
    · exact ⟨1, by simp, spinRow2, spin3⟩
    · exact ⟨-1, by simp, spin3, by simpa using spinRow2⟩
  obtain ⟨t,tt,h,k⟩ := pair
  refine ⟨j,t,tt,?_,?_⟩
  · simpa only [mul_one] using blockPartner false x i j t 1 h (by rw [c]; exact realColorRow _)
  · simpa only [mul_one] using blockPartner false x j i (-t) 1 k (by rw [c]; exact realColorRow _)

theorem flatInv (v : ℕ) : -(blockCharge false v) * blockCharge false v = 1 := by
  ext i k
  obtain ⟨x,a,rfl⟩ := slotAt_decompose i
  obtain ⟨b,t,tt,h,g⟩ := realMate x a
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (slotAt x b) (Finset.mem_univ _)]
  · rw [Matrix.neg_apply,h,if_pos rfl,g,Matrix.one_apply]
    by_cases e : k = slotAt x a
    · simp [e,tt]
    · simp [e,Ne.symm e]
  · intro j _ hj
    rw [Matrix.neg_apply,h,if_neg hj,neg_zero,zero_mul]

theorem flatSkew (v : ℕ) : (blockCharge false v)ᵀ = -(blockCharge false v) :=
  blockCharge_skew false v

open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock
open Actual1655.Physical Actual1655.Transport
open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {N : Side} {v : ℕ}

/-- The actual half-overlap in the real adjoint color frame, reindexed
by the same site equivalence as the insertion list. -/
def flatD (e : Site N ≃ Fin v) (U : Bkg N) : Op (Slots v) :=
  pull e (rotated axes U).overlap

theorem flatStart (e : Site N ≃ Fin v) (U : Bkg N) :
    blockCharge false v * flatD e U = realStart e U := by
  rw [← charge_flat e]
  exact pull_mul e (realCharge N) (rotated axes U).overlap

variable (β : ℝ) (b : Site N → Axis → Axis → Bool) (sym : SymmetricFaces b)
variable (e : Site N ≃ Fin v)
include sym

theorem flatPencil (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b)) (m : ℂ) :
    realMass e axes U m =
      affine (blockCharge false v * flatD e U) (blockCharge false v) m := by
  rw [flatStart e U]
  exact axes_pencil e U (support_cap β b sym U h) m

theorem flatStartSkew (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b)) :
    (blockCharge false v * flatD e U)ᵀ = -(blockCharge false v * flatD e U) := by
  have sk := support_skew β b sym U h e 0
  rw [flatPencil β b sym e U h 0, Contact1655.at0] at sk
  exact sk

/-- Recover D by multiplying the continuous transported zero-mass matrix
by the inverse charge on the left. No invertibility of D is required. -/
theorem flatContinuous :
    ContinuousOn (flatD e) (tsupport (gaugeDensity β b)) := by
  have hc := mass_on (tsupport (gaugeDensity β b))
    (fun U hu => (support_safe β b sym U hu).2.1) e 0
  have hr := ((continuousOn_const (c := rowMap e axes)).mul hc).mul
    (continuousOn_const (c := (rowMap e axes)ᵀ))
  apply ((continuousOn_const (c := -(blockCharge false v))).mul hr).congr
  intro U hu
  change flatD e U = -(blockCharge false v) *
    (rowMap e axes * massMatrix e U 0 * (rowMap e axes)ᵀ)
  rw [row_mass e axes axes_pair U (support_cap β b sym U hu),
    flatPencil β b sym e U hu 0, Contact1655.at0, ← mul_assoc, flatInv, one_mul]

/-- Pointwise equality of the undivided top coefficients, with the original
positive insertion order. The list can depend on the background and mass. -/
theorem flatInserted (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b)) (m : ℂ)
    (rs : Contact1655.Rows (Slots v)) :
    (inserted false (realMass e axes U m) rs).ofLp Finset.univ =
      Contact1655.ordinary
        (affine (blockCharge false v * flatD e U) (blockCharge false v) m) rs := by
  rw [← flatPencil β b sym e U h m, insertion_coefficient,
    original_column _ (support_skew β b sym U h e m), Contact1655.ordinary, actRows_at]

#print axioms flatInv
#print axioms flatSkew
#print axioms flatStart
#print axioms flatPencil
#print axioms flatStartSkew
#print axioms flatContinuous
#print axioms flatInserted
end Gauge1655
