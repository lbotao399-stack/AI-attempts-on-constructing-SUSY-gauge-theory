import BoundaryWords.TermMajorant
import BoundaryWords.ReferenceScale

/-! Bound all microscopic loads using the dimension and coefficient conditions already present in the construction, for any fixed label. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeDag.Symmetry LatticeDag.OneMap
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {tr : Trajectory} {k r d : ℕ} {R : Renormalization tr}
variable {V : Label} {n : ℕ} [NeZero n] {a m : ℝ}
variable {f g : ℕ → ℝ} {i N : ℕ}
variable {M : ℕ → ℝ}
open LatticeDag.BoundsSplit PairedWords
variable {D : Notes tr} {z : Constants}

theorem ren_growth (R : Renormalization tr) (i : ℕ) (h : V ∈ Label.dim r)
    (γ : List (Fin 4)) (l : List Factor) :
    Grows tr (fun N => ‖coeff l (R.ren i N V γ)‖) := by
  obtain ⟨C,c⟩ := R.ren_bound r V h γ l 1 zero_lt_one
  exact ((growth_const tr C).mul (spacing_power tr _)).mono
    (Eventually.of_forall fun N => ⟨norm_nonneg _,c i N⟩)

theorem word_growth (q : Reference tr i M) (l : List Factor) :
    Grows tr (fun N => wordCap (tr.a N) (M N) l) :=
  ((growth_const tr _).mul (q.root.pow _)).mul
    ((spacing_power tr _).mul (growth_const tr _))

theorem raw_growth (q : Reference tr i M) (R : Renormalization tr) (h : V ∈ Label.dim r)
    (γ : List (Fin 4)) :
    Grows tr (fun N => rawCap (tr.a N) (M N) r (R.ren i N V γ)) :=
  growth_sum (allowed r)
    (fun l N => ‖coeff l (R.ren i N V γ)‖ * wordCap (tr.a N) (M N) l) fun l _ =>
      (ren_growth R i h γ l).mul (word_growth q l)

def fieldCap (R : Renormalization tr) (i : ℕ) (V : Label) (r : ℕ)
    (M : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ γ ∈ derivatives r, rawCap (tr.a N) (M N) r (R.ren i N V γ)

theorem fieldCap_pos (R : Renormalization tr) (i : ℕ) (V : Label) (r : ℕ)
    (M : ℕ → ℝ) (N : ℕ) : 0 ≤ fieldCap R i V r M N :=
  Finset.sum_nonneg fun _ _ => rawCap_nn (tr.a_pos _) _ _ _

theorem field_growth (q : Reference tr i M) (R : Renormalization tr) (h : V ∈ Label.dim r) :
    Grows tr (fieldCap R i V r M) :=
  growth_sum (derivatives r)
    (fun γ N => rawCap (tr.a N) (M N) r (R.ren i N V γ)) fun γ _ => raw_growth q R h γ

#print axioms BoundaryWords.ren_growth
#print axioms BoundaryWords.word_growth
#print axioms BoundaryWords.raw_growth
#print axioms BoundaryWords.fieldCap
#print axioms BoundaryWords.fieldCap_pos
#print axioms BoundaryWords.field_growth

end BoundaryWords
end
