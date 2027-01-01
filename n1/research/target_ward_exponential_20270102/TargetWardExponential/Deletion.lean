import TargetWardExponential.CrossSign

/-! Collect by residual subwords. An empty residual contributes the measured coefficient with no unpaired fields. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {R D s t a b : Finset J} {θ : J ↪ J} {u F Z : Table J}
variable {c e : Finset J}
def coefficient (F : Table J) (s c : Finset J) :=
  if c ⊆ s then removeWeight p F (s \ c) c else 0

theorem collect_left (F : Table J) (h : s ⊆ R) (f : Finset J → ℂ → ℂ)
    (z : ∀ c, f c 0 = 0) :
    ∑ c ∈ R.powerset, f c (coefficient p F s c) =
    ∑ a ∈ s.powerset, f (s \ a) (removeWeight p F a (s \ a)) := by
  rw [← sum_subset (powerset_mono.mpr h)
    (f:=fun x => f x (coefficient p F s x))
    (fun x _ k => by rw [coefficient,if_neg (mt mem_powerset.mpr k),z]),
    residual_sum]
  refine sum_congr rfl fun a v => ?_
  rw [coefficient,if_pos sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powerset.mp v)]

theorem change_components [Fintype J] (w : Mirror p θ R) (hu : Pure p u)
    (z : u ∅ = 0) (q : Separate (R.map θ) u) (r : Reflected θ R u)
    (hs : s ⊆ R) (ht : t ⊆ R) (Z : Table J) :
    changeBy p u Z (s.map θ ∪ t) =
     ∑ c ∈ R.powerset, ∑ e ∈ R.powerset,
       conj (coefficient p (expTable p (-u)) s c) *
         coefficient p (expTable p (-u)) t e * Z (c.map θ ∪ e) := by
  let F := expTable p (-u)
  rw [changeBy,conv,sum_halves (mirror_disjoint p w hs ht),map_sum_words,
    collect_left p F hs (fun c l =>
      ∑ e ∈ R.powerset, conj l * coefficient p F t e * Z (c.map θ ∪ e)) (by simp)]
  refine sum_congr rfl fun a va => ?_
  rw [collect_left p F ht (fun e l =>
    conj (removeWeight p F a (s \ a)) * l * Z ((s \ a).map θ ∪ e)) (by simp)]
  exact sum_congr rfl fun b vb =>
    split_component p w hu z q r hs ht (mem_powerset.mp va) (mem_powerset.mp vb) Z

end
end TargetWardExponential

#print axioms TargetWardExponential.coefficient
#print axioms TargetWardExponential.collect_left
#print axioms TargetWardExponential.change_components
