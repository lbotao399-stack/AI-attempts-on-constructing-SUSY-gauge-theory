import TimeForms.Unique

/-! A translated kernel represents precisely the same ordered smeared functional. -/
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
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}
open LatticeDag.ChargeWitness
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q} {y₀ : E4}

def translated (y : E4) (P : FieldNodes.Points) : FieldNodes.Points :=
  fun k x => P k (fun j => x j + y)

theorem translate_inj (h : Injective x) (y : E4) : Injective fun j => x j + y :=
  fun _ _ e => h (add_right_cancel e)

theorem translate_repr (h : Invariant S) (a : FieldNodes.PointClauses S P o) (y : E4) :
    FieldNodes.PointClauses S (translated y P) o := by
  refine ⟨a.empty,?_,?_,?_,?_⟩
  · intro k A
    exact (a.smooth k A).comp
      (show ContDiffOn ℝ (↑(⊤:ℕ∞)) (fun x : Fin k → E4 => fun j => x j + y) _ from
        (by fun_prop : ContDiff ℝ (↑(⊤:ℕ∞)) (fun x : Fin k → E4 => fun j => x j + y)).contDiffOn)
      (fun _ e => translate_inj e y)
  · intro k A f t
    rw [← h k A f t y, a.kernel _ _ _ (shift_ordered t y)]
    rw [← integral_add_right_eq_self (fun x : Fin k → E4 =>
      P k x A * ∏ j, shiftT y (f j) (x j)) (fun _ => y)]
    congr 1
    funext x
    refine congrArg (fun z => translated y P k x A * z) (Finset.prod_congr rfl ?_)
    intro j _
    change f j (x j + y - y) = f j (x j)
    rw [add_sub_cancel_right]
  · intro k i j e A x q b
    exact a.even k i j e A _ (translate_inj q y) b
  · intro k i j e A x q b u
    exact a.odd k i j e A _ (translate_inj q y) b u

#print axioms TimeForms.translated
#print axioms TimeForms.translate_inj
#print axioms TimeForms.translate_repr

end TimeForms
end
