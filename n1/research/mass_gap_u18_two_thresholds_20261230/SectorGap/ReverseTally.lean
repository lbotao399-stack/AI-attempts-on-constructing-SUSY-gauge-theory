import SectorGap.ReverseCost

/-!
# One scalar inequality across all weights

Keep every lower weight as the upper index grows. No uniform
condition number of the bases and no diagonal exchange of the
successive limits is required.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes
namespace SectorGap.ReverseWard
open Dipole
open Filter
open scoped Topology

def tally (o : Ops) (n : Names) (k : ℕ) (K : Form) (δ : ℝ) : ℝ :=
  estimate o n K δ + ∑ i ∈ Finset.range (k+1), cost o n i K δ

variable {tr : Trajectory} {R : Renormalization tr}

def reading (s : Selection R) (o : Ops) (n : Names) (k : ℕ) (j : ℕ × Point.Stage) : ℝ :=
  tally o n k (regulated s o j.2) (Profiles.width j.1)

def price (s : Selection R) (o : Ops) (n : Names) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ∃ᶠ j in stages, reading s o n k j ≤ ε

variable {s : Selection R} {o : Ops} {G : Points} {M : Mixture}
  (H : Model s.S G o M) (n : Names)
include H

theorem limit_reading (k : ℕ) :
    Tendsto (reading s o n k) stages (𝓝 (tally o n k (kernel G o) 0)) := by
  have h := regulation (s := s) H.points
  have a (t : ℕ) : Tendsto (fun z => tally o n k (regulated s o z) (Profiles.width t))
      Point.layers (𝓝 (tally o n k (kernel G o) (Profiles.width t))) :=
    (estimate_limit h o n (Profiles.width_pos t)).add
      (tendsto_finset_sum _ fun i _ => limit n i h (Profiles.width_pos t))
  have b : Tendsto (fun t => tally o n k (kernel G o) (Profiles.width t)) atTop
      (𝓝 (tally o n k (kernel G o) 0)) :=
    (H.last n).add (tendsto_finset_sum _ fun i _ => last H n i)
  exact Point.successive (f := reading s o n k) (m := Point.layers)
    (Eventually.of_forall a) b

theorem base_nonneg : 0 ≤ estimate o n (kernel G o) 0 :=
  add_nonneg (add_nonneg (H.nonneg _) (H.loss_nonneg _ _ _)) (H.loss_nonneg _ _ _)

theorem base_le (k : ℕ) : estimate o n (kernel G o) 0 ≤ tally o n k (kernel G o) 0 :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nonneg H n i)

theorem lower_le {i k : ℕ} (hi : i ≤ k) :
    cost o n i (kernel G o) 0 ≤ tally o n k (kernel G o) 0 :=
  (Finset.single_le_sum (f := fun j => cost o n j (kernel G o) 0)
    (fun j _ => nonneg H n j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left (base_nonneg H n))

theorem exact_price : price s o n ↔ fits o n M ∧ ∀ k, ∃ b, Table o n M k b := by
  letI := live
  constructor
  · intro h
    have le {x : ℝ} (t : ∀ᶠ k in atTop, x ≤ tally o n k (kernel G o) 0) : x ≤ 0 := by
      by_contra! hx
      obtain ⟨k,w,b⟩ := ((h _ (half_pos hx)).and_eventually t).exists
      exact (not_le.mpr (half_lt_self hx))
        (b.trans (le_of_tendsto_of_frequently (limit_reading H n k) w))
    refine ⟨(H.exact_iff n).mp (le (Eventually.of_forall (base_le H n))),fun i => ?_⟩
    exact (zero H n i).mp (le_antisymm
      (le ((eventually_ge_atTop i).mono fun _ h => lower_le H n h)) (nonneg H n i))
  rintro ⟨a,b⟩ ε he
  apply Eventually.frequently
  apply Eventually.of_forall
  intro k
  have z : tally o n k (kernel G o) 0 ≤ 0 := by
    rw [tally,Finset.sum_eq_zero fun i _ => (zero H n i).mpr (b i),add_zero]
    exact (H.exact_iff n).mpr a
  exact (Dipole.ceiling (limit_reading H n k)).mpr z ε he

end SectorGap.ReverseWard

#print axioms SectorGap.ReverseWard.limit_reading
#print axioms SectorGap.ReverseWard.base_nonneg
#print axioms SectorGap.ReverseWard.base_le
#print axioms SectorGap.ReverseWard.lower_le
#print axioms SectorGap.ReverseWard.exact_price
