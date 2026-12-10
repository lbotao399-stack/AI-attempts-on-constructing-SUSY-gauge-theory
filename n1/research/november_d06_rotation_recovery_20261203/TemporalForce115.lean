import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! D06 R115: finite distinct-slot exterior jet and native cut algebra.
No Haar integral, Fock Hilbert construction or physical f-sum is mechanized. -/
open scoped BigOperators
namespace D06R115TemporalForce

theorem distinct_slot_jet [DecidableEq ι] (I : Finset ι) (t : ι → ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, t i j) - (∑ i ∈ I, t i i) =
      ∑ i ∈ I, ∑ j ∈ I.erase i, t i j := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.sum_erase_add (s:=I) (f:=t i) hi
  linarith

theorem second_affine_sign (a b : ℝ) : (-a)*(-b)+(-b)*(-a) = 2*a*b := by ring

theorem color_raw_jet (n C dΓL2 f2 q : ℝ)
    (hL : dΓL2 = -2*n) (hC : C = -f2)
    (hQ : q = f2 - dΓL2) : q = 2*n-C := by linarith

theorem native_temporal_force (n C b q g : ℝ)
    (hB : b = -n) (hQ : q = 2*n-C) (hWard : 2*b+q+g=0) :
    g = C := by linarith

theorem native_centered_temporal_force (G Gbar C Cbar : ℝ)
    (h : G=C) (hbar : Gbar=Cbar) : G-Gbar = C-Cbar := by linarith

theorem contact_profile_price (I : Finset ι) (u v : ι → ℝ) :
    ∑ i ∈ I, u i * v i ≤ ((∑ i ∈ I, (u i)^2) + (∑ i ∈ I, (v i)^2))/2 := by
  have h := Finset.sum_le_sum (s:=I) (f:=fun i => u i * v i)
    (g:=fun i => ((u i)^2 + (v i)^2)/2)
    (fun i hi => by nlinarith [sq_nonneg (u i-v i)])
  simp_rw [div_eq_mul_inv] at h ⊢
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at h
  exact h

#print axioms distinct_slot_jet
#print axioms second_affine_sign
#print axioms color_raw_jet
#print axioms native_temporal_force
#print axioms native_centered_temporal_force
#print axioms contact_profile_price
end D06R115TemporalForce
