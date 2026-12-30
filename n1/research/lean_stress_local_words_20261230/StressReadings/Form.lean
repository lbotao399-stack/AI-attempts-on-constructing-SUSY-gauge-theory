import StressReadings.Words
import StressReadings.Sampling

/-! A finite signed sum of continued ordered vacuum data, with adjoints on the left. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
/-- Retain the complex coefficients until after forming the sum. -/
def form (T : Theory) (S : Schwinger) (r : T.L → Label) (X Y : Combo T) (m : ℕ) : ℂ :=
  ∑ l ∈ X.support, ∑ l' ∈ Y.support,
    (conj (Y l') * X l) * value T S r (adj T l' ++ l) m

theorem pair_cpt {X Y : Combo T} (hx : X ∈ cpt T) (hy : Y ∈ cpt T)
    {l l' : StringOf T} (a : l ∈ X.support) (b : l' ∈ Y.support) :
    ∀ p ∈ adj T l' ++ l, HasCompactSupport p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with e | e
  · exact adj_cpt (fun q hq => hy b q hq) p e
  · exact hx a p e

theorem form_limit {P : Programme} (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) {r : (P.limit s).T.L → Label}
    (hr : Function.RightInverse r (P.limit s).read) {X Y : Combo (P.limit s).T}
    (hx : X ∈ cpt (P.limit s).T) (hy : Y ∈ cpt (P.limit s).T) :
    Tendsto (form (P.limit s).T s.S r X Y) atTop
      (𝓝 ⟪(vec (whole (P.limit s).T) Y : (P.limit s).T.H),
        (vec (whole (P.limit s).T) X : (P.limit s).T.H)⟫_ℂ) := by
  rw [inner_vec]
  refine tendsto_finset_sum _ fun l a => tendsto_finset_sum _ fun l' b => ?_
  rw [inner_word _ hf]
  exact (value_limit tie s hf hr _ (pair_cpt hx hy a b)).const_mul _

def estimate (S : Sampling T) (A : Schwinger) (r : T.L → Label) (i : Slot S) (m : ℕ) :=
  ‖form T A r (row S i) (row S i) m‖

theorem estimate_limit {P : Programme} (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) {r : (P.limit s).T.L → Label}
    (hr : Function.RightInverse r (P.limit s).read) (S : Sampling (P.limit s).T) (i : Slot S) :
    Tendsto (estimate S s.S r i) atTop (𝓝 (square S (whole (P.limit s).T) i)) := by
  have h := (form_limit tie s hf hr (row_compact S i) (row_compact S i)).norm
  rw [inner_self_eq_norm_sq_to_K] at h
  simpa [square] using h

#print axioms StressReadings.form
#print axioms StressReadings.pair_cpt
#print axioms StressReadings.form_limit
#print axioms StressReadings.estimate
#print axioms StressReadings.estimate_limit

end StressReadings
