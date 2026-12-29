import MovingResolvent

/-! Descending finite sums over *all* distinct singular heights.
The sentinel is negative, so the last contribution can be the kernel.
Compare the squared-height sweep in mass_gap_u08_spectral_20261228. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

open scoped Matrix.L2OpNorm
open Filter Topology

def below (S : Finset ℝ) (b : ℝ) := S.filter fun c => c < b

def lastHeight (S : Finset ℝ) (b : ℝ) :=
  (insert (-1) (below S b)).max' (insert_nonempty _ _)

theorem below_le (S : Finset ℝ) (b c : ℝ) (hc : c ∈ below S b) :
    c ≤ lastHeight S b := le_max' _ _ (mem_insert_of_mem hc)

theorem last_mem (S : Finset ℝ) (b : ℝ) (h : 0 ≤ lastHeight S b) :
    lastHeight S b ∈ below S b :=
  (mem_insert.mp (max'_mem _ (insert_nonempty _ _))).resolve_left (by
    change lastHeight S b ≠ -1
    linarith)

theorem lower_test (b a : ℝ) (ha : 0 ≤ a) :
    a ≤ lastHeight (heights U) b ↔
      ∃ c : ℝ, a ≤ c ∧ c < b ∧ (shifted U c).det = 0 := by
  constructor
  · intro ht
    obtain ⟨hc,hb⟩ := mem_filter.mp (last_mem _ _ (ha.trans ht))
    exact ⟨_,ht,hb,(singular_test U _ (ha.trans ht)).mp hc⟩
  · rintro ⟨c,ht,hb,hd⟩
    exact ht.trans (below_le _ _ c (mem_filter.mpr
      ⟨(singular_test U c (ha.trans ht)).mpr hd,hb⟩))

variable {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Config n)

theorem last_measurable (hd : Measurable (fun ω => overlap (g ω)))
    {b : Ω → ℝ} (hb : Measurable b) :
    Measurable (fun ω => lastHeight (heights (g ω)) (b ω)) := by
  apply measurable_of_Ici
  intro a
  change MeasurableSet {ω | a ≤ lastHeight (heights (g ω)) (b ω)}
  by_cases ha : a ≤ -1
  · have h (ω) : a ≤ lastHeight (heights (g ω)) (b ω) :=
      ha.trans (le_max' _ _ (mem_insert_self _ _))
    have hu : {ω | a ≤ lastHeight (heights (g ω)) (b ω)} = Set.univ :=
      Set.eq_univ_of_forall fun ω => h ω
    rw [hu]
    exact MeasurableSet.univ
  · have he (ω) : a ≤ lastHeight (heights (g ω)) (b ω) ↔
        max 0 a ≤ lastHeight (heights (g ω)) (b ω) := by
      rw [max_le_iff]
      refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
      have hh := mem_insert.mp (max'_mem (insert (-1) (below (heights (g ω)) (b ω)))
        (insert_nonempty _ _))
      exact heights_nonneg (g ω) (mem_filter.mp
        (hh.resolve_left (fun ht => ha (h.trans_eq ht)))).1
    have ht := (hd.prodMk hb) (root_presence (max 0 a))
    simp only [Set.preimage_setOf_eq,Set.mem_Ici,he,lower_test _ _ _ (le_max_left 0 a),
      shifted,inverseEnergy] at *
    exact ht

theorem one_height_sum (hd : Measurable (fun ω => overlap (g ω)))
    (F : Ω → ℝ → ℂ)
    (hF : ∀ c : Ω → ℝ, Measurable c → Measurable fun ω => F ω (c ω))
    (k : ℕ) {b : Ω → ℝ} (hb : Measurable b)
    (hk : ∀ ω, (below (heights (g ω)) (b ω)).card ≤ k) :
    Measurable (fun ω => ∑ c ∈ below (heights (g ω)) (b ω), F ω c) := by
  induction k generalizing b with
  | zero =>
    have he (ω) := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk ω))
    simp only [he,sum_empty]
    exact measurable_const
  | succ k ih =>
    let u := fun ω => lastHeight (heights (g ω)) (b ω)
    have hm : Measurable u := last_measurable g hd hb
    have he (ω) : below (heights (g ω)) (u ω) =
        (below (heights (g ω)) (b ω)).erase (u ω) := by
      by_cases h : 0 ≤ u ω
      · have h1 : u ω < b ω := (mem_filter.mp (last_mem _ _ h)).2
        ext c
        constructor
        · intro hc
          obtain ⟨h2,h3⟩ := mem_filter.mp hc
          exact mem_erase.mpr ⟨h3.ne,mem_filter.mpr ⟨h2,h3.trans h1⟩⟩
        · intro hc
          obtain ⟨h2,h3⟩ := mem_erase.mp hc
          exact mem_filter.mpr ⟨(mem_filter.mp h3).1,lt_of_le_of_ne (below_le _ _ c h3) h2⟩
      · ext c
        constructor
        · intro hc
          obtain ⟨h1,h2⟩ := mem_filter.mp hc
          exact False.elim (h ((heights_nonneg _ h1).trans h2.le))
        · intro hc
          have h1 := (mem_erase.mp hc).2
          exact False.elim (h ((heights_nonneg _ (mem_filter.mp h1).1).trans
            (below_le _ _ c h1)))
    have hk' (ω) : (below (heights (g ω)) (u ω)).card ≤ k := by
      rw [he]
      by_cases h : 0 ≤ u ω
      · rw [card_erase_of_mem (last_mem _ _ h)]
        exact Nat.sub_le_iff_le_add.mpr (hk ω)
      · have ht : below (heights (g ω)) (b ω) = ∅ := by
          apply eq_empty_of_forall_not_mem
          exact fun c hc => h ((heights_nonneg _ (mem_filter.mp hc).1).trans
            (below_le _ _ c hc))
        simp [ht]
    have hw (ω) :
        (∑ c ∈ below (heights (g ω)) (b ω), F ω c) =
        (∑ c ∈ below (heights (g ω)) (u ω), F ω c) +
          if 0 ≤ u ω then F ω (u ω) else 0 := by
      rw [he]
      split
      next h => exact (sum_erase_add _ _ (last_mem _ _ h)).symm
      next h =>
        have hx : u ω ∉ below (heights (g ω)) (b ω) :=
          fun h0 => h (heights_nonneg _ (mem_filter.mp h0).1)
        rw [erase_eq_of_not_mem hx,add_zero]
    simp only [hw]
    exact (ih hm hk').add (Measurable.ite (measurableSet_le measurable_const hm)
      (hF u hm) measurable_const)

theorem measurable_sum (hd : Measurable (fun ω => overlap (g ω)))
    (F : Ω → ℝ → ℂ)
    (hF : ∀ c : Ω → ℝ, Measurable c → Measurable fun ω => F ω (c ω)) :
    Measurable (fun ω => ∑ c ∈ heights (g ω), F ω c) := by
  let A := fun k : ℕ => fun ω => ∑ c ∈ below (heights (g ω)) (k:ℝ), F ω c
  have hm : ∀ k, Measurable (A k) := fun k =>
    one_height_sum g hd F hF (Fintype.card (Slot n)) measurable_const
      (fun ω => (card_filter_le _ _).trans (card_image_le.trans (by rw [card_univ])))
  apply measurable_of_tendsto_metrizable hm
  rw [tendsto_pi_nhds]
  intro ω
  obtain ⟨b,hb⟩ := (heights (g ω)).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt b
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with k hk
  have he : below (heights (g ω)) (k:ℝ) = heights (g ω) :=
    filter_true_of_mem (fun c hc => (hb hc).trans_lt (hN.trans_le (Nat.cast_le.mpr hk)))
  simp [A,he]

#print axioms XuGap.MovingObserver.below_le
#print axioms XuGap.MovingObserver.last_mem
#print axioms XuGap.MovingObserver.lower_test
#print axioms XuGap.MovingObserver.last_measurable
#print axioms XuGap.MovingObserver.one_height_sum
#print axioms XuGap.MovingObserver.measurable_sum

end XuGap.MovingObserver
