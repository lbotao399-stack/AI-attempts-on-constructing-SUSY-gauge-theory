import ChargeLimit.StationPullback

/-! The physical coarse Hessian is the actual principal submatrix of the full stationary Hessian on retained crossing coordinates. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

abbrev Coarse (N : ℕ+) := Edge N × Fin 3

def embed (N : ℕ+) : Coarse N ↪ Index N where
  toFun i := (Haar.straight N i.1,i.2)
  inj' := fun _ _ h => Prod.ext ((Haar.straight N).injective (congrArg Prod.fst h))
    (congrArg (fun k : Index N => k.2) h)

def impulse (i : Coarse N) : Tree.Links N :=
  fun a d x => if i = ((x,d),a) then 1 else 0

lemma place (i : Coarse N) : seed N (impulse i) = unit (embed N i) := by
  funext j
  obtain ⟨e,a⟩ := j
  by_cases h : e ∈ range (Haar.straight N)
  · obtain ⟨d,rfl⟩ := h
    rw [crossing,impulse,unit]
    have he : embed N i = (Haar.straight N d,a) ↔ i = (d,a) := by
      change embed N i = embed N (d,a) ↔ _
      exact (embed N).injective.eq_iff
    by_cases hk : i = (d,a)
    · rw [if_pos hk,if_pos (he.mpr hk)]
    rw [if_neg hk,if_neg (mt he.mp hk)]
  have hn : embed N i ≠ (e,a) := fun he => h ⟨i.1,congrArg Prod.fst he⟩
  rw [component,dif_neg h,unit,if_neg hn]

def coarseRow (s : ℝ) (A : Tree.Links N) (i : Coarse N) (S : Finset (Coarse N)) :=
  ∑ j ∈ S, |hessian (L.reduced s) A (impulse j) (impulse i)|

variable {A : Tree.Links N}

lemma restrict_row (hs : |s| ≤ L.radius) (ha : ‖A‖ < L.margin) (i : Coarse N)
    {S : Finset (Coarse N)} {T : Finset (Index N)} (h : ∀ j ∈ S, embed N j ∈ T) :
    L.coarseRow s A i S ≤ ∑ j ∈ T, |matrixOf (L.value s) (seed N A) (unit j) (embed N i)| := by
  let f := fun j => |matrixOf (L.value s) (seed N A) (unit j) (embed N i)|
  have hu : S.image (embed N) ⊆ T := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact h k hk
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) hu (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_image (embed N).injective.injOn] at he
  refine le_trans (le_of_eq ?_) he
  exact Finset.sum_congr rfl fun j _ => by rw [L.coarse hs ha,place,place]; rfl

theorem coarse_row (hs : |s| ≤ L.radius) (ha : ‖A‖ < L.margin) (i : Coarse N) :
    L.coarseRow s A i Finset.univ ≤ L.scale * (1+L.K) :=
  (L.restrict_row hs ha i (T:=Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
    (L.value_row hs ((seed_le _).trans_lt ha) _)

def distant (i : Coarse N) (n : ℕ) :=
  Finset.univ.filter fun j : Coarse N => ¬Near n (embed N i) (embed N j)

theorem coarse_tail (hs : |s| ≤ L.radius) (ha : ‖A‖ < L.margin) (i : Coarse N) (n : ℕ) :
    L.coarseRow s A i (distant i (n+2)) ≤ L.scale * (L.gain n * L.K) := by
  apply le_trans _ (L.value_tail hs ((seed_le _).trans_lt ha) (embed N i) n)
  apply L.restrict_row hs ha
  exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩

end Bounds

end ChargeLimit.Chart
