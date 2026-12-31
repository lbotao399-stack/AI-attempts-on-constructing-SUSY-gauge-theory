import BoundaryWords.DifferenceCount

/-! Uniform coefficient bound for a whole ordered product at positive reference mass. The estimate holds simultaneously for every link field and every offset. -/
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
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}
variable {A B L : SeriesWord} {u : ShiftedMark} {b e : ℕ}

theorem insert_cons (D : Notes tr) (i N : ℕ) (p : Mark) (w : Word) (U : Config (tr.size i N)) :
    inserted D i N (p::w) U = fieldAt D i N p U * inserted D i N w U := by
  simp only [inserted,List.map_cons,List.prod_cons,Pi.mul_apply]

theorem Powers.words (h : Powers D i M K) (μ : Fin 4) (L : SeriesWord) :
    ∀ᶠ N in atTop, ∀ j U,
      weighted (M N) (inserted D i N (shifted (PairedWords.delta tr μ N) j L) U) ≤
      scale tr N ^ costOf K L * (tr.a N)^depth L := by
  induction L with
  | nil =>
    exact Eventually.of_forall fun N j U => by
      simp [shifted,inserted,depth,costOf,weighted_one]
  | cons a L ih =>
    filter_upwards [h.differences μ a.base.1 a.base.2 a.degree,ih] with N g t j U
    rw [cost_cons,depth_cons,pow_add,pow_add]
    change weighted (M N) (inserted D i N (sampled _ j a :: shifted _ j L) U) ≤ _
    rw [insert_cons]
    have f := g ((j+a.offset) • PairedWords.delta tr μ N) U
    have A := scale_pos tr N
    have B := tr.a_pos N
    apply (weighted_mul _ _ _).trans
    exact (mul_le_mul f (t j U) (weighted_pos _ _) (by positivity)).trans_eq (by ring)

theorem zero_depth (w : Word) : depth (original w) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change depth (⟨a,0,0⟩ :: original w) = 0
    rw [depth_cons,ih]

#print axioms BoundaryWords.insert_cons
#print axioms BoundaryWords.Powers.words
#print axioms BoundaryWords.zero_depth

end BoundaryWords
end
