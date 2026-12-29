import XuGap.Sprint23MixedResponse

/-! Propagation of a site-dependent perturbation bound through the
intersection gas. This works for any two backgrounds and does not require
coefficientwise positivity or separate sampling of the two occurrences. -/
noncomputable section
namespace XuGap.Sprint23
open Finset Ring
variable {I V R : Type*} [DecidableEq V] [NormedCommRing R]
variable (X : I → Finset V)

/-- One extra factor for the maximal variation of the profile across a component. -/
def tilted (u : ℝ) (m : I → ℝ) (a : I → R) (A : Finset I) :=
  ∑ i ∈ A, m i * ‖a i‖ * (1+2*u)^(X i).card

variable {X} {A : Finset I} {a b : I → R} {u : ℝ} {m : I → ℝ} {f : V → ℝ}

theorem local_load {x : V} (hu : 0 ≤ u) (hm : ∀ i, 0 ≤ m i)
    (hf : 0 ≤ f x)
    (h : ∀ i ∈ hits X A x, stable u (f x*m i) (X i).card
      (avoid X a (free X A {x}) (X i)) (avoid X b (free X A {x}) (X i))) :
    ‖loadAt X a A x - loadAt X b A x‖ ≤
      budget X u (a-b) (hits X A x) + f x * tilted X u m b (hits X A x) := by
  unfold loadAt budget tilted
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨ha, _, hd⟩ := h i hi
  let z := avoid X a (free X A {x}) (X i)
  let w := avoid X b (free X A {x}) (X i)
  have ha' : ‖z‖ ≤ (1+2*u)^(X i).card := ha.trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hd' : ‖z-w‖ ≤ f x*m i * (1+2*u)^(X i).card := hd.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (mul_nonneg hf (hm i)))
  rw [Pi.sub_apply, show a i*z-b i*w = (a i-b i)*z+b i*(z-w) by ring]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ha' (norm_nonneg _))) ?_)
  exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hd' (norm_nonneg _))).trans_eq
    (by ring)

variable [NormOneClass R] [HasSummableGeomSeries R]

/-- A site influence profile f propagates through arbitrary further
intersections. Disconnected regions may have f identically zero. -/
theorem localized (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : ∀ i ∈ A, (X i).Nonempty)
    (hm : ∀ i, 0 ≤ m i) (hf : ∀ x, 0 ≤ f x)
    (hprop : ∀ i ∈ A, ∀ x ∈ X i, ∀ y ∈ X i, f y ≤ f x*m i)
    (ha : ∀ x, budget X u a (hits X A x) ≤ u/8)
    (hb : ∀ x, budget X u b (hits X A x) ≤ u/8)
    (ht : ∀ x, tilted X u m b (hits X A x) ≤ u/8)
    (hd : ∀ x, budget X u (a-b) (hits X A x) ≤ f x*u/8)
    (D : Finset V) (e : ℝ) (he : 0 ≤ e) (hcap : ∀ x ∈ D, f x ≤ e) :
    stable u e D.card (avoid X a A D) (avoid X b A D) := by
  classical
  induction A using Finset.strongInductionOn generalizing D e with
  | _ A ih =>
    by_cases hp : ∃ x ∈ D, (hits X A x).Nonempty
    · obtain ⟨x,hxd,i,hi⟩ := hp
      let B := free X A {x}
      have hs : B ⊂ A := by
        refine ⟨filter_subset _ _, fun h => ?_⟩
        obtain ⟨hi', hxi⟩ := mem_filter.mp hi
        exact disjoint_singleton_right.mp (mem_filter.mp (h hi')).2 hxi
      have hs' (y : V) : hits X B y ⊆ hits X A y :=
        fun _ hj => mem_filter.mpr ⟨hs.1 (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
      have hx' := fun j hj => hx j (hs.1 hj)
      have ha' := fun y => (budget_mono hu (hs' y)).trans (ha y)
      have hb' := fun y => (budget_mono hu (hs' y)).trans (hb y)
      have ht' (y : V) : tilted X u m b (hits X B y) ≤ u/8 := by
        refine le_trans ?_ (ht y)
        exact sum_le_sum_of_subset_of_nonneg (hs' y)
          (fun j _ _ => mul_nonneg (mul_nonneg (hm j) (norm_nonneg _)) (by positivity))
      have rec := ih B hs hx' (fun j hj => hprop j (hs.1 hj)) ha' hb' ht'
        (fun y => (budget_mono hu (hs' y)).trans (hd y))
      have hlocal := local_load hu hm (hf x) (a := a) (b := b) (A := A) (X := X)
        (fun j hj => rec (X j) (f x*m j) (mul_nonneg (hf x) (hm j))
          (hprop j (mem_filter.mp hj).1 x (mem_filter.mp hj).2))
      have hdiff : ‖loadAt X a A x - loadAt X b A x‖ ≤ e*u/4 := by
        refine (hlocal.trans (add_le_add (hd x) (mul_le_mul_of_nonneg_left
          (ht x) (hf x)))).trans ?_
        nlinarith [hcap x hxd]
      have ka := fun S => regular_unit S hu hu' hx' a ha'
      have kb := fun S => regular_unit S hu hu' hx' b hb'
      obtain ⟨ua,ub,q⟩ := stable_inverse hu hu' he
        ((load_bound hu (fun S => (ka S).2)).trans (ha x))
        ((load_bound hu (fun S => (kb S).2)).trans (hb x)) hdiff
      have ia := (ka ∅).1
      have ib := (kb ∅).1
      rw [← (avoid_site ia ua).2, ← (avoid_site ib ub).2] at q
      have hh := stable_mul hu he q (rec (D.erase x) e he
        (fun y hy => hcap y (mem_of_mem_erase hy)))
      rw [card_erase_add_one hxd, ← avoid_insert _ ia, ← avoid_insert _ ib, insert_erase hxd] at hh
      exact hh
    · have hfree : free X A D = A := by
        apply filter_true_of_mem
        intro i hi
        exact disjoint_left.mpr fun x hxi hxd => hp ⟨x,hxd,i,mem_filter.mpr ⟨hi,hxi⟩⟩
      unfold avoid
      rw [hfree,mul_inverse_cancel _ (regular_unit D hu hu' hx a ha).1,
        mul_inverse_cancel _ (regular_unit D hu hu' hx b hb).1,stable_one]
      exact ⟨one_le_pow₀ (by linarith), mul_nonneg he
        (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) _))⟩

end XuGap.Sprint23
#print axioms XuGap.Sprint23.tilted
#print axioms XuGap.Sprint23.local_load
#print axioms XuGap.Sprint23.localized
