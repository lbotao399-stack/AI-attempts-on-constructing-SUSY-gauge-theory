import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SourceProjectionGraph

/-- Source-site incidence costs no more than the number of charged generators.
A radius reserve per generator therefore pays a reserve per active site. -/
theorem site_reserve {ι σ : Type*} [DecidableEq σ] (J : Finset ι)
    (site : ι → σ) (δ : ℝ) (hδ : 0 ≤ δ) :
    Real.exp (δ * ((J.image site).card : ℝ)) ≤
      Real.exp (δ * (J.card : ℝ)) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hδ
  exact_mod_cast Finset.card_image_le

/-- The invariant factor of a projection can be taken outside the whole
averaged product; this does not assert arbitrary multiplicativity. -/
theorem invariant_factor {ι R : Type*} [CommSemiring R]
    (S : Finset ι) (w F : ι → R) (c : R) :
    (∑ i ∈ S, w i * (c * F i)) = c * ∑ i ∈ S, w i * F i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ac_rfl

/-- Connected source components pass the remaining site-count reserve
from their constituent labels to their union. -/
theorem union_site_reserve {ι σ : Type*} [DecidableEq σ]
    (I : Finset ι) (S : ι → Finset σ) (δ : ℝ) (hδ : 0 ≤ δ) :
    Real.exp (δ * ((I.biUnion S).card : ℝ)) ≤
      Real.exp (δ * ∑ i ∈ I, (S i).card) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hδ
  exact_mod_cast Finset.card_biUnion_le (s:=I) (t:=S)

/-- Two opposite Wilson nearest-neighbor projections on a root vector
force it to vanish; scalar form of the algebra used by the actual leg proof. -/
theorem opposite_projectors {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v g : V) (hp : v+g=0) (hm : v-g=0) : v=0 := by
  have h : (2:ℝ) • v = 0 := by
    rw [two_smul]
    calc
      v+v = (v+g)+(v-g) := by abel
      _ = 0 := by rw [hp, hm, add_zero]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

#print axioms site_reserve
#print axioms invariant_factor
#print axioms union_site_reserve
#print axioms opposite_projectors
end SourceProjectionGraph
