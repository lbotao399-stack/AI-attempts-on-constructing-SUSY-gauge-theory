import TargetReconstruction.FluxInputs.LatticeBase

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000


def near (N : ℕ) (m : Z) := (box N).image (fun d => d + m)

/-- The neighbours are exactly the points at distance at most N. -/
theorem mem_near {N : ℕ} {m n : Z} : n ∈ near N m ↔ ‖pt n - pt m‖ ≤ N := by
  rw [near, Finset.mem_image, ← pt_sub, ← mem_box]
  exact ⟨by rintro ⟨d,hd,rfl⟩; simpa using hd, fun h => ⟨n-m,h,sub_add_cancel _ _⟩⟩

/-- Neighbourhoods have a uniform cardinality. -/
theorem card_near (N : ℕ) (m : Z) : (near N m).card = (box N).card :=
  Finset.card_image_of_injective _ (add_left_injective m)

/-- Adding both orders of a double sum permits a symmetric upper estimate. -/
theorem sym_le (s : Finset Z) (F G : Z → Z → ℝ)
    (h : ∀ m n, F m n + F n m ≤ G m n + G n m) :
    ∑ m ∈ s, ∑ n ∈ s, F m n ≤ ∑ m ∈ s, ∑ n ∈ s, G m n := by
  have e := Finset.sum_le_sum (s := s) fun m _ => Finset.sum_le_sum (s := s) fun n _ => h m n
  simp only [Finset.sum_add_distrib] at e
  rw [← Finset.sum_comm (f := F), ← Finset.sum_comm (f := G)] at e
  linarith

def err (N : ℕ) (B : ℝ) (q : Z → ℝ) (m n : Z) :=
  if n ∈ near N m then B * q m ^ 2 else 0

/-- Summing local errors costs at most one neighbourhood per point. -/
theorem err_le (s : Finset Z) (N : ℕ) {B : ℝ} (hB : 0 ≤ B) (q : Z → ℝ) :
    ∑ m ∈ s, ∑ n ∈ s, err N B q m n ≤ (box N).card * B * ∑ m ∈ s, q m^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  unfold err
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← card_near N m]
  exact_mod_cast Finset.card_le_card (show s.filter (· ∈ near N m) ⊆ near N m from
    fun _ h => (Finset.mem_filter.mp h).2)

/-- A symmetric finite range kernel is bounded by its row mass and a squared difference error. -/
theorem volume_le (s : Finset Z) (N : ℕ) (w : Z → Z → ℝ) (a q : Z → ℝ) (z : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hs : ∀ m n, w n m = w m n)
    (hz : ∀ m ∈ s, a m ≠ 0 → ∑ n ∈ s, w m n = z)
    (hd : ∀ m n, -w m n * (a n - a m)^2 ≤ err N B q m n) :
    ∑ m ∈ s, ∑ n ∈ s, a m * a n * w m n ≤
      z * ∑ m ∈ s, a m^2 + (box N).card * B * ∑ m ∈ s, q m^2 := by
  let G (m n : Z) := a m^2 * w m n + err N B q m n
  refine (sym_le s (fun m n => a m * a n * w m n) G ?_).trans ?_
  · intro m n
    unfold G
    rw [hs m n]
    have h : 0 ≤ err N B q n m := by unfold err; split <;> positivity
    linarith only [hd m n, h]
  simp only [G, Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) (err_le s N hB q)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Finset.mul_sum]
  by_cases ha : a m = 0
  · simp [ha]
  rw [hz m hm ha, mul_comm]

/-- A local kernel with small diagonal has a small double sum. -/
theorem remainder_le (s : Finset Z) (N : ℕ) (w : Z → Z → ℝ) (q : Z → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hs : ∀ m n, w n m = w m n)
    (hz : ∀ m n, n ∉ near N m → w m n = 0)
    (hd : ∀ m n, w m n ≤ (B * q m^2 + B * q n^2)/2) :
    ∑ m ∈ s, ∑ n ∈ s, w m n ≤ (box N).card * B * ∑ m ∈ s, q m^2 := by
  refine (sym_le s w (err N B q) ?_).trans (err_le s N hB q)
  intro m n
  have e : m ∈ near N n ↔ n ∈ near N m := by rw [mem_near, mem_near, norm_sub_rev]
  rw [hs m n, err, err]
  simp only [e]
  split
  · linarith [hd m n]
  · rename_i h; simp [hz m n h]

end
end TargetReconstruction.Flux.Lattice

