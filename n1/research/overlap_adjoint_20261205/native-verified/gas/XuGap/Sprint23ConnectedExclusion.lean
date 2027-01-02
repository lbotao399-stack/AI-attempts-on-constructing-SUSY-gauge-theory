import XuGap.Sprint23RegularGas
import XuGap.Sprint23ExclusionEstimates

/-! Quantitative connected response of a finite regular gas. No lower bound
on its partition sum is an input. No division by a marked physical density. -/
noncomputable section
namespace XuGap.Sprint23
open Finset Ring
variable {I V R : Type*} [DecidableEq V] [NormedCommRing R]
variable (X : I → Finset V)

/-- All uses below prove invertibility of the regular gas in the same algebra. -/
def avoid (a : I → R) (A : Finset I) (D : Finset V) :=
  gas X a (free X A D) * inverse (gas X a A)

/-- The site hit after excluding all other components meeting the selected one. -/
def loadAt (a : I → R) (A : Finset I) (x : V) :=
  ∑ i ∈ hits X A x, a i * avoid X a (free X A {x}) (X i)

def budget (u : ℝ) (a : I → R) (B : Finset I) :=
  ∑ i ∈ B, ‖a i‖ * (1+2*u)^(X i).card

variable {X} {A B : Finset I} {a b : I → R} {x : V} {u e : ℝ}

omit [DecidableEq V] in
theorem budget_mono (hu : 0 ≤ u) (h : B ⊆ A) :
    budget X u a B ≤ budget X u a A :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => by positivity)

theorem gas_factor (h : IsUnit (gas X a (free X A {x}))) :
    gas X a A = gas X a (free X A {x}) * (1+loadAt X a A x) := by
  rw [gas_site X a A x, mul_add, mul_one]
  unfold loadAt
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  unfold avoid
  rw [free_single X A x (X i) (mem_filter.mp hi).2]
  rw [mul_left_comm, mul_left_comm (gas X a (free X A {x})), mul_inverse_cancel _ h, mul_one]

theorem avoid_site (h : IsUnit (gas X a (free X A {x})))
    (h' : IsUnit (1+loadAt X a A x)) :
    IsUnit (gas X a A) ∧ avoid X a A {x} = inverse (1+loadAt X a A x) := by
  have g := gas_factor h
  have hi : IsUnit (gas X a A) := g.symm ▸ h.mul h'
  refine ⟨hi, ?_⟩
  unfold avoid
  symm
  rw [eq_mul_inverse_iff_mul_eq _ _ _ hi, g, mul_left_comm, inverse_mul_cancel _ h', mul_one]

theorem avoid_insert (D : Finset V) (h : IsUnit (gas X a (free X A {x}))) :
    avoid X a A (insert x D) = avoid X a A {x} * avoid X a (free X A {x}) D := by
  unfold avoid
  rw [free_union, show ({x} : Finset V) ∪ D = insert x D by ext; simp]
  calc
    _ = gas X a (free X A (insert x D)) * inverse (gas X a A) *
        (gas X a (free X A {x}) * inverse (gas X a (free X A {x}))) := by
      rw [mul_inverse_cancel _ h, mul_one]
    _ = _ := by ring

theorem load_bound (hu : 0 ≤ u)
    (h : ∀ D, ‖avoid X a (free X A {x}) D‖ ≤ (1+u)^D.card) :
    ‖loadAt X a A x‖ ≤ budget X u a (hits X A x) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_mul_le _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left ((h (X i)).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)) (norm_nonneg _)

theorem load_change (hu : 0 ≤ u) (he : 0 ≤ e)
    (h : ∀ D, stable u e D.card (avoid X a (free X A {x}) D) (avoid X b (free X A {x}) D)) :
    ‖loadAt X a A x - loadAt X b A x‖ ≤
      budget X u (a-b) (hits X A x) + e * budget X u b (hits X A x) := by
  unfold loadAt budget
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  obtain ⟨ha, _, hd⟩ := h (X i)
  let z := avoid X a (free X A {x}) (X i)
  let w := avoid X b (free X A {x}) (X i)
  have ha' : ‖z‖ ≤ (1+2*u)^(X i).card := ha.trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hd' : ‖z-w‖ ≤ e * (1+2*u)^(X i).card := hd.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) he)
  rw [Pi.sub_apply, show a i*z-b i*w = (a i-b i)*z+b i*(z-w) by ring]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ha' (norm_nonneg _))) ?_)
  rw [mul_left_comm e]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hd' (norm_nonneg _))

variable [NormOneClass R] [HasSummableGeomSeries R]

theorem site_change (hu : 0 ≤ u) (hu' : u ≤ 1) (he : 0 ≤ e)
    (ha : budget X u a (hits X A x) ≤ u/8) (hb : budget X u b (hits X A x) ≤ u/8)
    (hd : budget X u (a-b) (hits X A x) ≤ e*u/8)
    (ia : IsUnit (gas X a (free X A {x}))) (ib : IsUnit (gas X b (free X A {x})))
    (h : ∀ D, stable u e D.card (avoid X a (free X A {x}) D) (avoid X b (free X A {x}) D)) :
    IsUnit (gas X a A) ∧ IsUnit (gas X b A) ∧ stable u e 1 (avoid X a A {x}) (avoid X b A {x}) := by
  have hdiff := (load_change hu he h).trans
    (add_le_add hd (mul_le_mul_of_nonneg_left hb he))
  obtain ⟨ua, ub, q⟩ := stable_inverse hu hu' he
    ((load_bound hu (fun D => (h D).1)).trans ha)
    ((load_bound hu (fun D => (h D).2.1)).trans hb) (hdiff.trans (by linarith))
  obtain ⟨ua', ea⟩ := avoid_site ia ua
  obtain ⟨ub', eb⟩ := avoid_site ib ub
  exact ⟨ua', ub', by rw [ea, eb]; exact q⟩

/-- Volume-free comparison. The two backgrounds need only sitewise bounds on
post-integration components. The perturbation may itself contain many marks. -/
theorem connected_exclusion (hu : 0 ≤ u) (hu' : u ≤ 1) (he : 0 ≤ e)
    (hx : ∀ i ∈ A, (X i).Nonempty)
    (ha : ∀ x, budget X u a (hits X A x) ≤ u/8)
    (hb : ∀ x, budget X u b (hits X A x) ≤ u/8)
    (hd : ∀ x, budget X u (a-b) (hits X A x) ≤ e*u/8) :
    IsUnit (gas X a A) ∧ IsUnit (gas X b A) ∧
      ∀ D, stable u e D.card (avoid X a A D) (avoid X b A D) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have step : ∀ x, (hits X A x).Nonempty →
        IsUnit (gas X a A) ∧ IsUnit (gas X b A) ∧
        stable u e 1 (avoid X a A {x}) (avoid X b A {x}) ∧
        IsUnit (gas X a (free X A {x})) ∧ IsUnit (gas X b (free X A {x})) ∧
        ∀ D, stable u e D.card (avoid X a (free X A {x}) D) (avoid X b (free X A {x}) D) := by
      rintro x ⟨i, hi⟩
      have hs : free X A {x} ⊂ A := by
        refine ⟨filter_subset _ _, fun hf => ?_⟩
        obtain ⟨hi', hxi⟩ := mem_filter.mp hi
        exact disjoint_singleton_right.mp (mem_filter.mp (hf hi')).2 hxi
      have hs' (y : V) : hits X (free X A {x}) y ⊆ hits X A y :=
        fun _ hj => mem_filter.mpr ⟨hs.1 (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
      have hrecur := ih _ hs (fun j hj => hx j (hs.1 hj))
        (fun y => (budget_mono hu (hs' y)).trans (ha y))
        (fun y => (budget_mono hu (hs' y)).trans (hb y))
        (fun y => (budget_mono hu (hs' y)).trans (hd y))
      obtain ⟨ia,ib,st⟩ := site_change hu hu' he (ha x) (hb x) (hd x) hrecur.1 hrecur.2.1 hrecur.2.2
      exact ⟨ia,ib,st,hrecur⟩
    have units : IsUnit (gas X a A) ∧ IsUnit (gas X b A) := by
      rcases eq_empty_or_nonempty A with rfl | ⟨i,hi⟩
      · simp [gas, packs]
      obtain ⟨x,hxi⟩ := hx i hi
      have k := step x ⟨i, mem_filter.mpr ⟨hi,hxi⟩⟩
      exact ⟨k.1,k.2.1⟩
    refine ⟨units.1, units.2, fun D => ?_⟩
    by_cases hp : ∃ x ∈ D, (hits X A x).Nonempty
    · obtain ⟨x,hxd,hxt⟩ := hp
      obtain ⟨_,_,s,ia,ib,h⟩ := step x hxt
      have hh := stable_mul hu he s (h (D.erase x))
      rw [card_erase_add_one hxd, ← avoid_insert _ ia, ← avoid_insert _ ib, insert_erase hxd] at hh
      exact hh
    · have hf : free X A D = A := by
        apply filter_true_of_mem
        intro i hi
        exact disjoint_left.mpr fun x hxi hxd => hp ⟨x,hxd,i,mem_filter.mpr ⟨hi,hxi⟩⟩
      unfold avoid
      rw [hf,mul_inverse_cancel _ units.1,mul_inverse_cancel _ units.2,stable_one]
      exact ⟨one_le_pow₀ (by linarith), mul_nonneg he
        (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) _))⟩

end XuGap.Sprint23
#print axioms XuGap.Sprint23.avoid
#print axioms XuGap.Sprint23.loadAt
#print axioms XuGap.Sprint23.budget
#print axioms XuGap.Sprint23.budget_mono
#print axioms XuGap.Sprint23.gas_factor
#print axioms XuGap.Sprint23.avoid_site
#print axioms XuGap.Sprint23.avoid_insert
#print axioms XuGap.Sprint23.load_bound
#print axioms XuGap.Sprint23.load_change
#print axioms XuGap.Sprint23.site_change
#print axioms XuGap.Sprint23.connected_exclusion
