import TargetWardExponential.Partition
import TargetWardExponential.Conjugate

/-! The cross sign drops out only on contributing even blocks. All internal shuffles of the two remaining words are retained. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {R D s t a b : Finset J} {θ : J ↪ J} {u F Z : Table J}
variable {c e : Finset J}
def removeWeight (F : Table J) (a c : Finset J) := shuffle p a c * F a

theorem cross_factor (w : Mirror p θ R) (v : Pure p F)
    (r : Reflected θ R F) (ha : a ⊆ R) (hb : b ⊆ R)
    (hc : c ⊆ R) (he : e ⊆ R) (d : Disjoint a c) :
    shuffle p (a.map θ ∪ b) (c.map θ ∪ e) * (F (a.map θ) * F b) =
      conj (removeWeight p F a c) * removeWeight p F b e := by
  by_cases z : F b = 0
  · simp [removeWeight,z]
  have g := mirror_disjoint p w hc hb
  have k : shuffle p b (c.map θ) = 1 := by
    rw [← even_commutes p g (v _ z),precedes p w hc hb]
  rw [left_union p (mirror_disjoint p w ha hb),
    right_union p _ (mirror_disjoint p w hc he),
    right_union p _ (mirror_disjoint p w hc he),k,precedes p w ha he,
    removeWeight,removeWeight,← mirror_factor p w v r ha hc d]
  ring

theorem two_halves [Fintype J] (w : Mirror p θ R) (hu : Pure p u)
    (z : u ∅ = 0) (q : Separate (R.map θ) u) (ha : a ⊆ R) (hb : b ⊆ R) :
    expTable p (-u) (a.map θ ∪ b) =
      expTable p (-u) (a.map θ) * expTable p (-u) b := by
  have k : a.map θ ⊆ R.map θ := map_subset_map.mpr ha
  have h := mirror_disjoint p w (Subset.refl R) hb
  rw [half_coefficients p z hu q,left_selection k h,union_sdiff_distrib,
    sdiff_eq_empty_iff_subset.mpr k,sdiff_eq_self_of_disjoint h.symm,empty_union,
    precedes p w ha hb,one_mul]

theorem split_component [Fintype J] (w : Mirror p θ R) (hu : Pure p u)
    (z : u ∅ = 0) (q : Separate (R.map θ) u) (r : Reflected θ R u)
    (hs : s ⊆ R) (ht : t ⊆ R) (ha : a ⊆ s) (hb : b ⊆ t) (Z : Table J) :
    shuffle p (a.map θ ∪ b) ((s.map θ ∪ t) \ (a.map θ ∪ b)) *
      expTable p (-u) (a.map θ ∪ b) * Z ((s.map θ ∪ t) \ (a.map θ ∪ b)) =
    conj (removeWeight p (expTable p (-u)) a (s \ a)) *
      removeWeight p (expTable p (-u)) b (t \ b) * Z ((s \ a).map θ ∪ (t \ b)) := by
  have i := ha.trans hs
  have j := hb.trans ht
  rw [sdiff_halves (mirror_disjoint p w hs ht) (map_subset_map.mpr ha) hb,
    ← Finset.map_sdiff,two_halves p w hu z q i j,
    cross_factor p w (exp_even p (even_neg p hu)) (mirror_exp p w hu r) i j
      (sdiff_subset.trans hs) (sdiff_subset.trans ht) disjoint_sdiff]

end
end TargetWardExponential

#print axioms TargetWardExponential.removeWeight
#print axioms TargetWardExponential.cross_factor
#print axioms TargetWardExponential.two_halves
#print axioms TargetWardExponential.split_component
