import BoundaryWords.ExactMean
import PairedWords.ExactNotes
import BoundaryWords.Suppression
import BoundaryWords.SeaTest

/-! The positive reference bound controls the exact scalar jet of every ordered field. No new growth condition on counterterms is used. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i N : ℕ} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {tr : Trajectory} {a β m : ℝ} {x y : Site n} {P Q : Raw}
variable {D : Notes tr} {V : Label} {z : Constants}
variable {R : Renormalization tr} {M : ℕ → ℝ}
variable {γ : List (Fin 4)} {r : ℕ}

theorem exact_powers (q : Reference tr i M) (R : Renormalization (massless tr)) :
    ScalarPowers tr (exactNumbers R) i := by
  intro V
  obtain ⟨r,e⟩ := LatticeDag.OneMap.exists_dim V
  refine ⟨derivatives r,Eventually.of_forall fun N =>
    (numbers_support R i N V).trans (sampled_orders R e i N),?_⟩
  intro γ _
  have a := raw_growth (tr:=massless tr) (i:=i) (M:=M)
    ⟨q.mass,q.inverse,q.partition⟩ R e γ
  apply (q.partition.mul a).mono
  filter_upwards [q.mass] with N h
  refine ⟨norm_nonneg _,?_⟩
  rw [numbers_at _ _ _ _ _ 0]
  exact expectation_envelope (tr.lattice i N).even
    (good_order (good_poly (tr.a N) 0 (R.ren i N V γ))) h.1 h.2 (tr.β i N)
    (fun U => bound_ren R i N e h.1 h.2 U 0 γ)

theorem exact_data (p : Covariant D.R) (v : ∀ μ V, D.θ μ V = lrefl (μ-1) V) :
    NumberData (exactNotes D) (exactNumbers D.R) :=
  ⟨p,v,exact_mean D.R,numbers_reflect p⟩

#print axioms BoundaryWords.exact_powers
#print axioms BoundaryWords.exact_data

end BoundaryWords
end
