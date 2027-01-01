import NativeWindow.Cut

/-! A cut preserves definite parity, reflection and geometric test conditions, even for mixed weights. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}

def Respect (D : Notes tr) :=
  (∀ d v, v ∈ D.G → window d v ∈ D.G) ∧
    ∀ d μ v, window d (D.θ μ v) = D.θ μ (window d v)

theorem respect {P : Programme} {B : Notes P.tr} {X : LatticeGap.Xi.Auxiliary P}
    (h : Renorm X B) : Respect B := by
  constructor
  · rw [h.generators]
    intro n x u
    rcases u with p|p
    · exact Or.inl (by rw [← window_parity,p])
    · exact Or.inr (by rw [← window_parity,p,map_neg])
  · intro n μ x
    rw [h.reflection,h.reflection,window_refl]

theorem cut_refl (a : Respect D) (d : ℕ) (μ : Fin 4) (w : BoundsSplit.Word) :
    cut d (reflW D.θ μ w) = reflW D.θ μ (cut d w) := by
  simp only [cut,reflW,List.map_reverse,List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro p _
  exact Prod.ext (a.2 d μ p.1) rfl

theorem cut_inside (h : Inside tr i δ w) (d : ℕ) : Inside tr i δ (cut d w) := by
  intro p k
  obtain ⟨q,e,rfl⟩ := List.mem_map.mp k
  exact h q e

theorem cut_sep (h : w.Pairwise (Sep δ)) (d : ℕ) : (cut d w).Pairwise (Sep δ) := by
  rw [cut,List.pairwise_map]
  exact h

theorem cut_dim (p : Mark) (e : p ∈ cut d w) : p.1 ∈ Label.dim d := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp e
  exact window_dim _ _

theorem cut_labels (a : Respect D) (h : ∀ p ∈ w, p.1 ∈ D.G) (d : ℕ) :
    ∀ p ∈ cut d w, p.1 ∈ D.G := by
  intro p e
  obtain ⟨q,f,rfl⟩ := List.mem_map.mp e
  exact a.1 _ _ (h _ f)

end NativeWindow

#print axioms NativeWindow.respect
#print axioms NativeWindow.cut_refl
#print axioms NativeWindow.cut_inside
#print axioms NativeWindow.cut_sep
#print axioms NativeWindow.cut_dim
#print axioms NativeWindow.cut_labels
