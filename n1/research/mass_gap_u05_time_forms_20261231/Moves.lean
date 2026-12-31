import TimeForms.TurnSub

/-! Transport of individually centered blocks, including contact terms. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}

def box (tr : Trajectory) (i : ℕ) (w : Word) : Prop := ∀ p ∈ w, InBox tr i p.2

def stepWord (x : E4) (w : Word) := w.map (shiftM x)

theorem box_step {x : E4} (h : box tr i (stepWord x w)) :
    ∀ p ∈ w, InBox tr i (shiftT x p.2) := by
  intro p hp
  exact h _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem step_corr (R : Renormalization tr) (N : ℕ) (d : Fin 4 → ℤ) (h : box tr i w)
    (g : box tr i (stepWord (latticeVec tr N d) w)) :
    corrAO R i N (stepWord (latticeVec tr N d) w) = corrAO R i N w :=
  corr_translate R i N d _ h (box_step g)

theorem step_product (R : Renormalization tr) (N : ℕ) (d : ℤ) (h : box tr i w)
    (g : box tr i (stepWord (latticeVec tr N (ray d)) w)) (U : Config (tr.size i N)) :
    seqProduct R i N (stepWord (latticeVec tr N (ray d)) w) U =
    (roll _ d).sub (seqProduct R i N w ((roll _ d).cfg U)) := by
  induction w with
  | nil => simp [seqProduct,stepWord]
  | cons p w ih =>
    have hf := h p (by simp)
    have hg := box_step g p (by simp)
    have sw : box tr i (stepWord (latticeVec tr N (ray d)) w) :=
      fun x hx => g x (List.mem_cons_of_mem _ hx)
    specialize ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) sw
    simp only [seqProduct,stepWord,List.map_cons,List.prod_cons,Pi.mul_apply,map_mul] at ih ⊢
    rw [ih]
    congr 1
    simp only [shiftM,fieldAO, map_sub,AlgHom.commutes,roll]
    rw [move_mean R i N _ _ hf hg,smear_translate R i N p.1 _ (fun x => rfl) hf hg U,order_move]

#print axioms TimeForms.box
#print axioms TimeForms.stepWord
#print axioms TimeForms.box_step
#print axioms TimeForms.step_corr
#print axioms TimeForms.step_product

end TimeForms
end
