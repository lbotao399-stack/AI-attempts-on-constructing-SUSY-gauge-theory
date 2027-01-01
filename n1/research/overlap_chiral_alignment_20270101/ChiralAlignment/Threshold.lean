import ChiralAlignment.Flux

/-! Quantitative separation in the physical order of limits. Each accuracy may use a different fixed probe and a different positive floor. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

abbrev Table := ℕ → ℕ → ℂ

def Sample (A B : Table) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ i in atTop, ∃ᶠ N in atTop,
    c ≤ ‖B i N‖ ∧ ‖A i N‖ ≤ ε * ‖B i N‖

def Fixed (A B : Table) : Prop :=
  Tiny A ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ ‖B i N‖

variable {A B : Table} {ε : ℝ} {z : ℂ}

theorem sample (h : Fixed A B) (hp : 0 < ε) : Sample A B ε := by
  obtain ⟨u,c,k,v⟩ := h
  refine ⟨c,k,Eventually.frequently ?_⟩
  filter_upwards [u _ (mul_pos hp k),v] with i a b
  apply Eventually.frequently
  filter_upwards [a,b] with N ha hb
  exact ⟨hb,ha.le.trans (mul_le_mul_of_nonneg_left hb hp.le)⟩

theorem floor_of (h : Tiny fun i N => B i N - z) (k : z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ ‖B i N‖ := by
  have p := half_pos (norm_pos_iff.mpr k)
  refine ⟨_,p,?_⟩
  filter_upwards [h _ p] with i a
  filter_upwards [a] with N ha
  have t := norm_sub_norm_le z (B i N)
  rw [norm_sub_rev] at t
  linarith

theorem obstruction (e : ‖z‖ * ε < 1)
    (h : Tiny fun i N => B i N - z * A i N) : ¬ Sample A B ε := by
  rintro ⟨c,k,w⟩
  have t := sub_pos.mpr e
  apply w
  filter_upwards [h _ (mul_pos t k)] with i u
  intro v
  apply v
  filter_upwards [u] with N d
  rintro ⟨b,a⟩
  have l := norm_sub_norm_le (B i N) (z * A i N)
  rw [norm_mul] at l
  linarith only [l,d,mul_le_mul_of_nonneg_left b t.le,
    mul_le_mul_of_nonneg_left a (norm_nonneg z)]

theorem inverse_accuracy (z : ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ‖z‖ * ε < 1 := by
  refine ⟨(‖z‖+1)⁻¹, by positivity, ?_⟩
  rw [← div_eq_mul_inv,div_lt_one (by positivity)]
  linarith

end ChiralAlignment

#print axioms ChiralAlignment.sample
#print axioms ChiralAlignment.floor_of
#print axioms ChiralAlignment.obstruction
#print axioms ChiralAlignment.inverse_accuracy
