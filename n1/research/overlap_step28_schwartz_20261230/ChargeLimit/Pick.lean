import ChargeLimit.LeastChoice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A Borel selector for closed relations with values in a nonempty
separable proper metric space. No choice of sigma algebra on a space
of unbounded operators is necessary. -/
noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Topology
namespace ChargeLimit.Selection

def size (n : ℕ) : ℝ := (1/2)^n
lemma size_pos (n : ℕ) : 0 < size n := by unfold size; positivity
lemma size_tend : Tendsto size atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {X Y : Type*} [MetricSpace Y] [SeparableSpace Y] [Nonempty Y]
  (F : Set (X × Y))

def finer (n : ℕ) (a : X → Y) (x : X) (i : ℕ) : Prop :=
  hit F x (size (n+1)) (denseSeq Y i) ∧ dist (a x) (denseSeq Y i) ≤ size n + size (n+1)

def center : ℕ → X → Y
  | 0 => fun x => denseSeq Y (first (fun x i => hit F x (size 0) (denseSeq Y i)) x)
  | n+1 => fun x => denseSeq Y (first (finer F n (center n)) x)

lemma center_ok {x : X} (h : ∃ y, (x,y) ∈ F) (n : ℕ) :
    hit F x (size n) (center F n x) ∧
      dist (center F n x) (center F (n+1) x) ≤ size n + size (n+1) := by
  have h₀ : hit F x (size 0) (center F 0 x) := by
    apply first_ok (fun x i => hit F x (size 0) (denseSeq Y i))
    obtain ⟨y,hy⟩ := h
    obtain ⟨i,hi⟩ := (denseRange_denseSeq Y).exists_dist_lt y (size_pos 0)
    exact ⟨i,y,hy,hi.le⟩
  have hs (m : ℕ) (hh : hit F x (size m) (center F m x)) :
      hit F x (size (m+1)) (center F (m+1) x) ∧
        dist (center F m x) (center F (m+1) x) ≤ size m + size (m+1) := by
    apply first_ok (finer F m (center F m))
    obtain ⟨y,hy,hd⟩ := hh
    obtain ⟨i,hi⟩ := (denseRange_denseSeq Y).exists_dist_lt y (size_pos (m+1))
    rw [dist_comm] at hd
    exact ⟨i,⟨y,hy,hi.le⟩,(dist_triangle _ y _).trans (add_le_add hd hi.le)⟩
  have ha : hit F x (size n) (center F n x) := by
    induction n with
    | zero => exact h₀
    | succ m ih => exact (hs m ih).1
  exact ⟨ha,(hs n ha).2⟩

variable [ProperSpace Y]

def pick (x : X) := limUnder atTop (fun n => center F n x)

lemma center_tend (x : X) : Tendsto (fun n => center F n x) atTop (𝓝 (pick F x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric (1/2) (3/2) (by norm_num)
  intro n
  by_cases h : ∃ y, (x,y) ∈ F
  · apply (center_ok F h n).2.trans
    unfold size
    rw [pow_succ]
    exact le_of_eq (by ring)
  · have he (k : ℕ) : center F k x = denseSeq Y 0 := by
      cases k with
      | zero =>
        simp only [center]
        rw [first_empty]
        rintro ⟨_,y,hy,_⟩
        exact h ⟨y,hy⟩
      | succ k =>
        simp only [center]
        rw [first_empty]
        rintro ⟨_,⟨y,hy,_⟩,_⟩
        exact h ⟨y,hy⟩
    simp only [he,dist_self]
    positivity

variable [TopologicalSpace X] {F}

theorem pick_mem (hc : IsClosed F) {x : X} (h : ∃ y, (x,y) ∈ F) : (x,pick F x) ∈ F := by
  choose y hy hd using fun n => (center_ok F h n).1
  have ht : Tendsto y atTop (𝓝 (pick F x)) := by
    apply (center_tend F x).congr_dist
    apply squeeze_zero (fun n => dist_nonneg) _ size_tend
    exact fun n => (dist_comm _ _).le.trans (hd n)
  exact hc.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds ht) (Eventually.of_forall hy)

variable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem measurable_center (hc : IsClosed F) (n : ℕ) : Measurable (center F n) := by
  have hd : Measurable (denseSeq Y) := measurable_from_nat
  induction n with
  | zero => exact hd.comp (first_measurable _ fun _ => (closed_hit hc _ _).measurableSet)
  | succ n ih =>
    rw [center]
    apply hd.comp
    apply first_measurable
    intro i
    exact (closed_hit hc _ _).measurableSet.inter
      (measurableSet_le (ih.dist measurable_const) measurable_const)

theorem measurable_pick (hc : IsClosed F) : Measurable (pick F) :=
  measurable_of_tendsto_metrizable (measurable_center hc) (tendsto_pi_nhds.mpr (center_tend F))

end ChargeLimit.Selection
