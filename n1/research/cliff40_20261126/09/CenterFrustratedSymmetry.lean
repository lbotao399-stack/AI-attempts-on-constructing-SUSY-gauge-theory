import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Finite sign and energy-count algebra for the nonlocal center-frustrated
holonomy sectors. Actual cover-gauge branch covariance, Haar transport and
positive-measure conditional fiber argument remain written analysis.
These statements do not assert local order or mixing obstruction. -/
namespace CenterFrustratedSymmetry
open scoped BigOperators

def targetSign (cut parity : Bool) : ℤ :=
  if cut then 1 else if parity then -1 else 1

def twistSign (cut : Bool) : ℤ := if cut then 1 else -1

/-- The center-valued target survives translation in the second direction
followed by the flat cochain with a single exceptional plane. -/
theorem target_translate_twist (cut parity : Bool) :
    twistSign cut * targetSign cut (!parity) = targetSign cut parity := by
  cases cut <;> cases parity <;> norm_num [twistSign,targetSign]

/-- The plane away from the exceptional cut has exactly central -1
plaquette and the cut exactly +1. -/
theorem target_face_sign (cut parity : Bool) :
    targetSign cut parity * targetSign cut (!parity) = twistSign cut := by
  cases cut <;> cases parity <;> norm_num [twistSign,targetSign]

/-- A parity coordinate really flips under one cyclic translation on
every even scheduled period, including the seam. -/
theorem even_period_parity_step (n x : ℕ) (_hn : 0 < n) (he : Even n) :
    ((x+1)%n)%2 = 1-x%2 := by
  obtain ⟨k,hk⟩ := he
  have hd : 2 ∣ n := ⟨k,by omega⟩
  rw [Nat.mod_mod_of_dvd _ hd]
  omega

/-- The flat cochain is NOT a periodic center coboundary: multiplying
around a complete even cycle with one exception gives holonomy -1. -/
theorem twist_cycle_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι)
    (he : Even (Fintype.card ι)) :
    (∏ i : ι, (if i=o then (1:ℤ) else -1)) = -1 := by
  classical
  let Z : ι → ℤ := fun i => if i=o then 1 else -1
  have hc : 0 < Fintype.card ι := by
    let : Nonempty ι := ⟨o⟩
    exact Fintype.card_pos
  obtain ⟨k,hk⟩ := he
  have hodd : Odd (Fintype.card ι-1) := ⟨k-1,by omega⟩
  change (∏ i, Z i) = _
  calc
    _ = Z o * ∏ i ∈ Finset.univ.erase o, Z i :=
      (Finset.mul_prod_erase Finset.univ Z (Finset.mem_univ o)).symm
    _ = ∏ _i ∈ Finset.univ.erase o, (-1:ℤ) := by
      simp only [Z, ite_eq_left rfl, one_mul]
      apply Finset.prod_congr rfl
      intro i hi
      exact ite_eq_right (Finset.mem_erase.mp hi).1
    _ = (-1:ℤ)^(Fintype.card ι-1) := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ]
    _ = _ := hodd.neg_one_pow

def flipCount {R : Type*} : List (Bool×R) → ℕ
  | [] => 0
  | a::L => (if a.1 then 1 else 0)+flipCount L

/-- Pulling real central signs out of an arbitrary ordered noncommuting
Wilson product does not reverse or symmetrize its matrix factors. -/
theorem central_sign_product {R : Type*} [Ring R] (L : List (Bool×R)) :
    (L.map (fun a => if a.1 then -a.2 else a.2)).prod =
      (-1:R)^flipCount L * (L.map Prod.snd).prod := by
  induction L with
  | nil => simp [flipCount]
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons, ih,flipCount]
    have hcomm : Commute ((-1:R)^flipCount L) a.2 :=
      (Commute.neg_one_left a.2).pow_left _
    cases a.1
    · simp
      rw [← mul_assoc, ← hcomm.eq]
      noncomm_ring
    · simp [pow_add]
      rw [← mul_assoc, ← hcomm.eq]
      noncomm_ring

/-- A finite symmetry-preserving positive-law weighted odd observable
has exactly zero expectation. This is the finite analogue of the
actual Haar measure-preserving change of variables. -/
theorem odd_symmetry_mean_zero {ι : Type*} [Fintype ι]
    (S : ι ≃ ι) (w f : ι → ℝ)
    (hw : ∀ x, w (S x)=w x) (hf : ∀ x, f (S x)=-f x) :
    (∑ i, w i*f i) = 0 := by
  have h := S.sum_comp (fun i => w i*f i)
  simp_rw [hw,hf,mul_neg,Finset.sum_neg_distrib] at h
  linarith

/-- Finite successive-link modification cost. Applied to one link per
transverse cycle, this is an area cost, not proof of a local phase. -/
theorem link_change_telescoping (H : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (h : ∀ k<n, H (k+1) ≤ H k+C) :
    H n ≤ H 0+C*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self _)))
    have hn := h n (Nat.lt_succ_self _)
    rw [Nat.cast_succ]
    linarith

/-- Positive independent Haar cap mass on each changed coordinate
remains positive on the finite product; no uniform thermodynamic lower
bound is asserted. -/
theorem finite_cap_positive (c : ℝ) (n : ℕ) (hc : 0<c) :
    0<c^n := pow_pos hc _

/-- An area-order energy excess divided by four-dimensional volume
vanishes like 1/N. This says nothing about the sign sector's probability. -/
theorem area_density_cost (C N : ℝ) (hN : 0<N) :
    (C*N^3)/N^4=C/N := by field_simp

#print axioms target_translate_twist
#print axioms target_face_sign
#print axioms even_period_parity_step
#print axioms twist_cycle_sign
#print axioms central_sign_product
#print axioms odd_symmetry_mean_zero
#print axioms link_change_telescoping
#print axioms finite_cap_positive
#print axioms area_density_cost
end CenterFrustratedSymmetry
