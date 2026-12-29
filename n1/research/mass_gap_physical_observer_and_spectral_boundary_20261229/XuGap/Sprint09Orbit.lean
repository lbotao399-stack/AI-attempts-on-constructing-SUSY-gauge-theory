import XuGap.Sprint09Near
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.ENNReal.BigOperators

/-!
Finite sampling of a fixed physical window under joint translations.
The visit count multiplies the variation as well as the initial mass.
No derivatives of sharp indicator functions occur.
-/
namespace XuGap.Sprint09
noncomputable section
open Finset MeasureTheory
open scoped ENNReal Classical

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

def visits (m : ℕ) (J : ℕ → Finset ι) (j : ι) : ℕ :=
  ((range (m+1)).filter fun k => j ∈ J k).card

def variation (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range m, |f (k+1) - f k|

theorem path_upper (m : ℕ) (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ m) :
    f k ≤ f 0 + variation m f := by
  have h1 := sum_le_sum (s := range k) fun i _ => le_abs_self (f (i+1) - f i)
  rw [sum_range_sub f k] at h1
  have h2 : variation k f ≤ variation m f :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => abs_nonneg _)
  unfold variation at *
  linarith only [h1, h2]

def single (x : Spectrum ι) (w : ℝ) (j : ι) : ℝ := (w * mark x j)^2

def envelope (m : ℕ) (X : ℕ → Spectrum ι) (w : ℕ → ℝ) (j : ι) : ℝ :=
  single (X 0) (w 0) j + variation m (fun k => single (X k) (w k) j)

theorem envelope_bound (m : ℕ) (X : ℕ → Spectrum ι) (w : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (j : ι) :
    envelope m X w j ≤ single (X 0) (w 0) j +
      ∑ k ∈ range m, max (cost (w (k+1)) (w k) (X (k+1)) (X k) j)
        (cost (w k) (w (k+1)) (X k) (X (k+1)) j) := by
  exact add_le_add_left (sum_le_sum fun k _ =>
    cofactor_abs (hw (k+1)) (hw k) (X (k+1)) (X k) j) _

/-- The exact visit statistic can be bounded before gauge integration. -/
def orbitBound (m : ℕ) (X : ℕ → Spectrum ι) (w : ℕ → ℝ) (J : ℕ → Finset ι) : ℝ :=
  ∑ j, (visits m J j : ℝ) * envelope m X w j

theorem visit_bound (m : ℕ) (X : ℕ → Spectrum ι) (w : ℕ → ℝ) (J : ℕ → Finset ι) :
    (∑ k ∈ range (m+1), selected (J k) (w k) (X k)) ≤ orbitBound m X w J := by
  calc
    _ ≤ ∑ k ∈ range (m+1), ∑ j ∈ J k, envelope m X w j := by
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro j _
      exact path_upper m (fun n => single (X n) (w n) j)
        (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = ∑ k ∈ range (m+1), ∑ j, if j ∈ J k then envelope m X w j else 0 := by
      apply sum_congr rfl
      intro k _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl

/-- Count a label once per boundary encounter, including equality. -/
theorem visits_le (m : ℕ) (X : ℕ → Spectrum ι) (a δ κ : ℝ) (G : Finset ℝ)
    (j : ι) (L : ℕ)
    (h : ∀ b ∈ grid a δ G, ((range (m+1)).filter fun k =>
        (1-κ)*(X k).c j ≤ (1+κ)*b ∧ (1-κ)*b ≤ (1+κ)*(X k).c j).card ≤ L) :
    visits m (fun k => boundary (X k) a δ κ G) j ≤ (grid a δ G).card * L := by
  let S := fun b => (range (m+1)).filter fun k =>
    (1-κ)*(X k).c j ≤ (1+κ)*b ∧ (1-κ)*b ≤ (1+κ)*(X k).c j
  have hsub : ((range (m+1)).filter fun k => j ∈ boundary (X k) a δ κ G) ⊆
      (grid a δ G).biUnion S := by
    intro k hk
    obtain ⟨hk', hj⟩ := mem_filter.mp hk
    obtain ⟨b, hb, hw⟩ := (mem_filter.mp hj).2.2.2
    exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hk', hw⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum (s := grid a δ G) (f := fun b => (S b).card) (g := fun _ => L) h)

theorem selected_nonneg (J : Finset ι) (w : ℝ) (x : Spectrum ι) :
    0 ≤ selected J w x := sum_nonneg fun _ _ => sq_nonneg _

variable [MeasurableSpace Ω] [Group Ω] [MeasurableMul Ω]
variable (μ : Measure Ω) [Measure.IsMulLeftInvariant μ]

/-- Lower integrals allow the inequality without any hidden Bochner fallback.
For the original measurable sorted heights these are ordinary positive integrals. -/
theorem haar_sum (n : ℕ) (p : ℕ → Ω) (f : Ω → ℝ≥0∞) :
    (n : ℝ≥0∞) * (∫⁻ z, f z ∂μ) ≤ ∫⁻ z, ∑ k ∈ range n, f (p k * z) ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    have hh := le_lintegral_add (μ := μ)
      (fun z => ∑ k ∈ range n, f (p k * z)) (fun z => f (p n * z))
    rw [lintegral_mul_left_eq_self] at hh
    exact (add_le_add_right ih _).trans hh

/-- Single-spectrum occupancy under joint left translations of the original law.
The measure is Haar. Every non-Haar factor belongs inside w. -/
theorem haar_occupancy (m : ℕ) (p : ℕ → Ω) (X : Ω → Spectrum ι)
    (w : Ω → ℝ) (a δ κ : ℝ) (G : Finset ℝ) :
    ((m+1 : ℕ) : ℝ≥0∞) *
      (∫⁻ z, ENNReal.ofReal (selected (boundary (X z) a δ κ G) (w z) (X z)) ∂μ) ≤
    ∫⁻ z, ENNReal.ofReal (orbitBound m (fun k => X (p k * z)) (fun k => w (p k * z))
      (fun k => boundary (X (p k * z)) a δ κ G)) ∂μ := by
  refine (haar_sum μ (m+1) p (fun z =>
    ENNReal.ofReal (selected (boundary (X z) a δ κ G) (w z) (X z)))).trans ?_
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => selected_nonneg _ _ _)]
  exact ENNReal.ofReal_le_ofReal (visit_bound m _ _ _)

/-- Diameter of one rational strip in the original c coordinate. -/
theorem strip_diameter {κ b c d : ℝ} (hk : 0 ≤ κ) (hk' : κ < 1)
    (hc : (1-κ)*c ≤ (1+κ)*b ∧ (1-κ)*b ≤ (1+κ)*c)
    (hd : (1-κ)*d ≤ (1+κ)*b ∧ (1-κ)*b ≤ (1+κ)*d) :
    (1-κ^2) * |c-d| ≤ 4*κ*b := by
  have hp : 0 ≤ 1+κ := by positivity
  have hm : 0 ≤ 1-κ := sub_nonneg.mpr hk'.le
  rcases le_total d c with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left hc.1 hp, mul_le_mul_of_nonneg_left hd.2 hm]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left hd.1 hp, mul_le_mul_of_nonneg_left hc.2 hm]

/-- A finite separation test for the visit count. It can be used on each
monotone segment, without interpolating eigenvectors or moving any boundary. -/
theorem separated_visits (m : ℕ) (X : ℕ → Spectrum ι) (a δ κ : ℝ) (G : Finset ℝ)
    (j : ι) (L : ℕ) (hk : 0 ≤ κ) (hk' : κ < 1)
    (h : ∀ b ∈ grid a δ G, ∀ k ≤ m, ∀ l ≤ m, k + L ≤ l →
      4*κ*b < (1-κ^2) * |(X k).c j - (X l).c j|) :
    visits m (fun k => boundary (X k) a δ κ G) j ≤ (grid a δ G).card * L := by
  apply visits_le
  intro b hb
  let T := (range (m+1)).filter fun k =>
    (1-κ)*(X k).c j ≤ (1+κ)*b ∧ (1-κ)*b ≤ (1+κ)*(X k).c j
  change T.card ≤ L
  by_cases hn : T.Nonempty
  · let k := T.min' hn
    have hkT : k ∈ T := min'_mem T hn
    have hs : T ⊆ Ico k (k+L) := by
      intro l hl
      refine mem_Ico.mpr ⟨min'_le T l hl, ?_⟩
      by_contra! hkl
      have hk0 := mem_filter.mp hkT
      have hl0 := mem_filter.mp hl
      have hg := h b hb k (Nat.le_of_lt_succ (mem_range.mp hk0.1))
        l (Nat.le_of_lt_succ (mem_range.mp hl0.1)) hkl
      exact (not_le.mpr hg) (strip_diameter hk hk' hk0.2 hl0.2)
    simpa using card_le_card hs
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- A deterministic visit cap at good centers. Every exceptional label
retains its full path envelope, with no probability estimate hidden here. -/
theorem bad_center_bound (m : ℕ) (X : ℕ → Spectrum ι) (w : ℕ → ℝ)
    (J : ℕ → Finset ι) (bad : Finset ι) (L : ℕ)
    (h : ∀ j ∉ bad, visits m J j ≤ L) :
    orbitBound m X w J ≤ (L:ℝ) * (∑ j, envelope m X w j) +
      ((m+1 : ℕ):ℝ) * ∑ j ∈ bad, envelope m X w j := by
  have he : ∀ j, 0 ≤ envelope m X w j := fun j =>
    add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have hsum : (∑ j ∈ bad, envelope m X w j) =
      ∑ j, if j ∈ bad then envelope m X w j else 0 := by rw [← sum_filter]; simp
  rw [hsum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hj : j ∈ bad
  · rw [if_pos hj]
    have hcard : visits m J j ≤ m+1 := by
      unfold visits
      exact (card_filter_le _ _).trans_eq (card_range _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (he j)).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (he j)))
  · rw [if_neg hj, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h j hj)) (he j)

end
end XuGap.Sprint09

#print axioms XuGap.Sprint09.path_upper
#print axioms XuGap.Sprint09.envelope_bound
#print axioms XuGap.Sprint09.visit_bound
#print axioms XuGap.Sprint09.visits_le
#print axioms XuGap.Sprint09.selected_nonneg
#print axioms XuGap.Sprint09.haar_sum
#print axioms XuGap.Sprint09.haar_occupancy
#print axioms XuGap.Sprint09.strip_diameter
#print axioms XuGap.Sprint09.separated_visits
#print axioms XuGap.Sprint09.bad_center_bound
