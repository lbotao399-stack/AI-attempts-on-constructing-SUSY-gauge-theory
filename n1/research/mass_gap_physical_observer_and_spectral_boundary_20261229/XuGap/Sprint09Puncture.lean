import XuGap.Sprint09Orbit
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
An endpoint lying exactly on the separating boundary need not be charged.
We allow the other endpoint to be just outside the fixed physical window.
This is a bound on the original read, with no change of its cutoff.
-/
namespace XuGap.Sprint09
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Remove equality to the witnessing boundary only. A different, nearby
boundary may still witness membership. -/
def puncture (B : Finset ℝ) (κ c : ℝ) : Prop :=
  ∃ b ∈ B, c ≠ b ∧ (1-κ)*c ≤ (1+κ)*b ∧ (1-κ)*b ≤ (1+κ)*c

def fringe (x : Spectrum ι) (B : Finset ℝ) (κ : ℝ) : Finset ι :=
  univ.filter fun j => puncture B κ (x.c j)

omit [Fintype ι] [DecidableEq ι] in
theorem edge_fringe (x : Spectrum ι) {i j : ι} {κ t u q : ℝ} {B : Finset ℝ}
    (hk : 0 ≤ κ) (hk' : κ < 1) (hq : 0 < q)
    (ht : |t| * x.c i = q * x.s i) (hu : |u| * x.c j = q * x.s j)
    (h : near κ t u) (hb : crosses B (x.c i) (x.c j)) :
    puncture B κ (x.c i) ∨ puncture B κ (x.c j) := by
  obtain ⟨b, hB, hcross⟩ := hb
  have hm := sub_nonneg.mpr hk'.le
  have hp : 0 ≤ 1+κ := by positivity
  rcases hcross with ⟨hil, hjr⟩ | ⟨hjl, hir⟩
  · right
    refine ⟨b, hB, hjr.ne', (near_height x hk hq hu ht (near_symm h)).trans
      (mul_le_mul_of_nonneg_left hil hp), ?_⟩
    exact (mul_le_mul_of_nonneg_left hjr.le hm).trans (by
      linarith only [mul_nonneg hk (x.hc j)])
  · left
    refine ⟨b, hB, hir.ne', (near_height x hk hq ht hu h).trans
      (mul_le_mul_of_nonneg_left hjl hp), ?_⟩
    exact (mul_le_mul_of_nonneg_left hir.le hm).trans (by
      linarith only [mul_nonneg hk (x.hc i)])

theorem transfer_cost {κ t u : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1/3)
    (h : near κ t u) (r : ℝ) : (r*t)^2 ≤ 4 * (r*u)^2 := by
  have ht : |t| ≤ 2 * |u| := by
    linarith only [near_radius hk (near_symm h),
      mul_le_mul_of_nonneg_right hk' (abs_nonneg t),
      mul_le_mul_of_nonneg_right hk' (abs_nonneg u)]
  have hs := (sq_le_sq₀ (abs_nonneg t) (by positivity)).mpr ht
  rw [mul_pow, sq_abs, sq_abs] at hs
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg r)]

theorem mode_charge (x : Spectrum ι) (t : Modes ι → ℝ) {q : ℝ} (g : ℝ)
    (hx : ∀ j, 0 < x.c j) (ht : ∀ i, |t i| * x.c i.1 = q * x.s i.1)
    (J : Finset ι) (i : Modes ι) (hi : i.1 ∈ J) :
    (g * vacuum x * t i)^2 = charge J x (g*q) i := by
  rw [charge, if_pos hi]
  have hq' : |t i| = q * x.s i.1 / x.c i.1 :=
    (eq_div_iff (hx _).ne').mpr (ht i)
  have htrace := trace_mark x i.1 (hx _).ne' q
  rw [← hq', sq_abs] at htrace
  calc
    _ = g ^ 2 * (vacuum x ^ 2 * t i ^ 2) := by ring
    _ = _ := by rw [htrace]; ring

theorem charge_nonneg (J : Finset ι) (x : Spectrum ι) (w : ℝ) (i : Modes ι) :
    0 ≤ charge J x w i := by
  unfold charge
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem fringe_endpoint (x : Spectrum ι) (t : Modes ι → ℝ)
    {κ q : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1/3) (hq : 0 < q)
    (hx : ∀ j, 0 < x.c j) (ht : ∀ i, |t i| * x.c i.1 = q * x.s i.1)
    (a δ g : ℝ) (G : Finset ℝ) (i j : Modes ι) :
    endpoint x t a δ κ g G i j ≤ charge (fringe x (grid a δ G) κ) x (g*q) i +
      4 * charge (fringe x (grid a δ G) κ) x (g*q) j := by
  let J := fringe x (grid a δ G) κ
  have hi := charge_nonneg J x (g*q) i
  have hj := charge_nonneg J x (g*q) j
  unfold endpoint
  split
  next h =>
    rcases edge_fringe x hk (by linarith) hq (ht i) (ht j) h.2.1 h.2.2 with h1 | h2
    · rw [mode_charge x t g hx ht J i (mem_filter.mpr ⟨mem_univ _, h1⟩)]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hj)
    · refine (transfer_cost hk hk' h.2.1 (g * vacuum x)).trans ?_
      rw [mode_charge x t g hx ht J j (mem_filter.mpr ⟨mem_univ _, h2⟩)]
      exact le_add_of_nonneg_left hi
  next => exact add_nonneg hi (mul_nonneg (by norm_num) hj)

/-- A fixed-cutoff atom at either endpoint causes no floor in this bound. -/
theorem punctured_occupancy (x : Spectrum ι) (t : Modes ι → ℝ)
    (U : Fin 4 → Matrix.unitaryGroup (Modes ι) ℂ)
    {κ q : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1/3) (hq : 0 < q)
    (hx : ∀ j, 0 < x.c j) (ht : ∀ i, |t i| * x.c i.1 = q * x.s i.1)
    (a δ g : ℝ) (G : Finset ℝ) :
    nearRead x t U a δ κ g G ≤ 160 * selected (fringe x (grid a δ G) κ) (g*q) x := by
  let J := fringe x (grid a δ G) κ
  let W := charge J x (g*q)
  have h := fringe_endpoint x t hk hk' hq hx ht a δ g G
  calc
    _ ≤ ∑ ν, ∑ i, ∑ j, Complex.normSq (U ν i j) * (5*W i + 5*W j) := by
      apply sum_le_sum
      intro ν _
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
      change _ ≤ 5*charge (fringe x (grid a δ G) κ) x (g*q) i +
        5*charge (fringe x (grid a δ G) κ) x (g*q) j
      linarith only [h i j, h j i]
    _ = 8 * ∑ i, 5 * W i := four_phase_mass U (fun i => 5 * W i)
    _ = _ := by rw [← mul_sum]; unfold W J; rw [charge_sum]; ring

theorem puncture_eventually_false {κ : ℕ → ℝ} (hk : Tendsto κ atTop (𝓝 0))
    (B : Finset ℝ) (c : ℝ) : ∀ᶠ n in atTop, ¬puncture B (κ n) c := by
  have h : ∀ᶠ n in atTop, ∀ b ∈ B,
      ¬(c ≠ b ∧ (1-κ n)*c ≤ (1+κ n)*b ∧ (1-κ n)*b ≤ (1+κ n)*c) := by
    apply (eventually_all_finset B).mpr
    intro b _
    have hl : ∀ d : ℝ, Tendsto (fun n => (1-κ n)*d) atTop (𝓝 d) :=
      fun d => by simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hk).mul_const d
    have hr : ∀ d : ℝ, Tendsto (fun n => (1+κ n)*d) atTop (𝓝 d) :=
      fun d => by simpa using ((tendsto_const_nhds (x := (1:ℝ))).add hk).mul_const d
    rcases lt_trichotomy c b with hcb | hcb | hcb
    · exact ((hr c).eventually_lt (hl b) hcb).mono fun _ hh h' => (not_le.mpr hh) h'.2.2
    · exact Eventually.of_forall fun _ h' => h'.1 hcb
    · exact ((hr b).eventually_lt (hl c) hcb).mono fun _ hh h' => (not_le.mpr hh) h'.2.1
  exact h.mono fun _ h' ⟨b, hb, hp⟩ => h' b hb hp

omit [DecidableEq ι] in
theorem fringe_empty {κ : ℕ → ℝ} (hk : Tendsto κ atTop (𝓝 0))
    (B : Finset ℝ) (x : Spectrum ι) : ∀ᶠ n in atTop, fringe x B (κ n) = ∅ := by
  have h : ∀ᶠ n in atTop, ∀ j, ¬puncture B (κ n) (x.c j) :=
    eventually_all.mpr fun j => puncture_eventually_false hk B (x.c j)
  exact h.mono fun _ hh => filter_eq_empty_iff.mpr fun j _ => hh j

/- Vacuum plus one-mark mass is at most the full mass polynomial at m=1.
This estimate contains no factor equal to the number of modes. -/
omit [Fintype ι] in
theorem one_mass_cap (x : Spectrum ι) (S : Finset ι) :
    (∏ i ∈ S, x.c i ^ 2) +
      (∑ j ∈ S, x.s j ^ 2 * ∏ i ∈ S.erase j, x.c i ^ 2) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [prod_insert hk, sum_insert hk, erase_insert hk]
    have he : (∑ j ∈ S, x.s j ^ 2 * ∏ i ∈ (insert k S).erase j, x.c i ^ 2) =
        x.c k ^ 2 * (∑ j ∈ S, x.s j ^ 2 * ∏ i ∈ S.erase j, x.c i ^ 2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hne : k ≠ j := by rintro rfl; exact hk hj
      rw [erase_insert_of_ne hne, prod_insert (fun h => hk (mem_of_mem_erase h))]
      ring
    rw [he]
    have hs : 0 ≤ ∑ j ∈ S, x.s j ^ 2 * ∏ i ∈ S.erase j, x.c i ^ 2 :=
      sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => sq_nonneg _)
    have hc : x.c k ^ 2 ≤ 1 := by linarith only [x.circle k, sq_nonneg (x.s k)]
    linarith only [ih, mul_le_mul_of_nonneg_right hc hs,
      congrArg (fun z : ℝ => z * ∏ i ∈ S, x.c i ^ 2) (x.circle k)]

theorem selected_cap (x : Spectrum ι) (J : Finset ι) (w : ℝ) : selected J w x ≤ w^2 := by
  have hu : (∑ j, mark x j ^ 2) ≤ 1 := by
    simp_rw [mark_eq, mul_pow, ← prod_pow]
    exact (le_add_of_nonneg_left (prod_nonneg fun _ _ => sq_nonneg _)).trans
      (one_mass_cap x univ)
  have hJ : (∑ j ∈ J, mark x j ^ 2) ≤ ∑ j, mark x j ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => sq_nonneg _)
  unfold selected
  simp only [mul_pow, ← mul_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hJ.trans hu) (sq_nonneg w)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_puncture (B : Finset ℝ) (κ : ℝ) (c : Ω → ℝ) (hc : Measurable c) :
    MeasurableSet {z | puncture B κ (c z)} := by
  have he : {z | puncture B κ (c z)} =
      ⋃ b ∈ B, {z | c z ≠ b ∧ (1-κ)*c z ≤ (1+κ)*b ∧ (1-κ)*b ≤ (1+κ)*c z} := by
    ext z
    simp only [puncture, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  rw [he]
  apply Finset.measurableSet_biUnion
  intro b _
  exact (measurableSet_eq_fun hc (measurable_const (a := b))).compl.inter
    ((measurableSet_le (measurable_const.mul hc) measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul hc)))

theorem measurable_fringe (B : Finset ℝ) (κ : ℝ) (X : Ω → Spectrum ι) (w : Ω → ℝ)
    (hc : ∀ j, Measurable fun z => (X z).c j) (hw : Measurable w) :
    Measurable fun z => selected (fringe (X z) B κ) (w z) (X z) := by
  unfold selected fringe
  simp only [sum_filter, mul_pow, mass_pair]
  apply Finset.measurable_sum
  intro j _
  apply Measurable.ite (measurable_puncture B κ _ (hc j)) _ measurable_const
  exact (hw.pow_const 2).mul ((measurable_const.sub ((hc j).pow_const 2)).mul
    (Finset.measurable_prod _ fun i _ => (hc i).pow_const 2))

/-- Fixed regulator only. Arbitrarily many atoms are allowed, including at
the selected outer cutoff. The dominating integral is just the bare density. -/
theorem fringe_limit (μ : Measure Ω) (B : Finset ℝ) (X : Ω → Spectrum ι) (w : Ω → ℝ)
    (hc : ∀ j, Measurable fun z => (X z).c j) (hw : Measurable w)
    (hf : (∫⁻ z, ENNReal.ofReal (w z ^ 2) ∂μ) ≠ ∞)
    {κ : ℕ → ℝ} (hk : Tendsto κ atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ z, ENNReal.ofReal
      (selected (fringe (X z) B (κ k)) (w z) (X z)) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (f := fun _ => 0) (fun z => ENNReal.ofReal (w z ^ 2))
    (fun k => (measurable_fringe B (κ k) X w hc hw).ennreal_ofReal)
    (fun _ => Eventually.of_forall fun _ => ENNReal.ofReal_le_ofReal (selected_cap _ _ _)) hf
  have hl : ∀ᵐ z ∂μ, Tendsto (fun k => ENNReal.ofReal
      (selected (fringe (X z) B (κ k)) (w z) (X z))) atTop (𝓝 0) := by
    refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [fringe_empty hk B (X z)] with k he
    simp [he, selected]
  simpa using h hl

end
end XuGap.Sprint09

#print axioms XuGap.Sprint09.edge_fringe
#print axioms XuGap.Sprint09.transfer_cost
#print axioms XuGap.Sprint09.mode_charge
#print axioms XuGap.Sprint09.charge_nonneg
#print axioms XuGap.Sprint09.fringe_endpoint
#print axioms XuGap.Sprint09.punctured_occupancy
#print axioms XuGap.Sprint09.puncture_eventually_false
#print axioms XuGap.Sprint09.fringe_empty
#print axioms XuGap.Sprint09.one_mass_cap
#print axioms XuGap.Sprint09.selected_cap
#print axioms XuGap.Sprint09.measurable_puncture
#print axioms XuGap.Sprint09.measurable_fringe
#print axioms XuGap.Sprint09.fringe_limit
