import OriginalFields.Diagonal
import OriginalFields.Reality

/-! Bound all time translates and descend to the chosen adjoint modulo null fields. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

theorem ReadsPlain.bounded (r : ReadsPlain D S) (g : Grid D) (h : FiniteTail D)
    (a : FieldNodes.PointClauses S P o) (b : Agrees o D) :
    BoundedTime S o := by
  intro F F' Ft hF e u
  obtain ⟨C,y⟩ := r.diagonal g h a hF
  refine ⟨C,fun t ht => ?_⟩
  have p : ∀ j, FieldNodes.Positive (![F,pushed t F] j) := by
    intro j
    fin_cases j
    · exact hF
    exact pushed_positive ht hF
  have z := y 0 le_rfl
  rw [TimeForms.front,pushed_zero] at z
  rw [time_reflected b e,pushed_eq (u t ht)]
  have m := r.gram h p
  let A := schwingerMatrix D S 0 (![F,pushed t F])
  change Gram A at m
  have y' := y t ht
  change (A 0 0).re ≤ C at z
  change (A 1 1).re ≤ C at y'
  change ‖A 0 1‖ ≤ C
  exact pair_norm m z y'

theorem ReadsPlain.reflection (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V) (r : ReadsPlain D S) (g : Grid D) (h : FiniteTail D)
    (a : FieldNodes.PointClauses S P o) (b : Agrees o D) (p : StarParity P o) :
    FieldNodes.ReflectionClauses S P o := by
  have v := r.real h g b
  refine ⟨?_,v,r.bounded g h a b,null_star a p v b m,?_⟩
  · intro n c F F' e u
    obtain ⟨t,f,d⟩ := r.form h b c F F' e u
    rw [d,Complex.ofReal_re]
    exact f
  · intro V
    rw [star_twice b m,sub_self]
    exact (FieldNodes.null P).zero_mem

theorem ReadsPlain.modulo (r : ReadsPlain D S) (g : Grid D) (h : FiniteTail D)
    (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (a : FieldNodes.PointClauses S P o) (p : FieldNodes.RotationClauses P o)
    (e : Compatible D P o) : FieldNodes.ReflectionClauses S P o :=
  Full.modulo (fun _ _ => r.reflection m g h) m a (rotation_parity p) e

#print axioms OriginalFields.ReadsPlain.bounded
#print axioms OriginalFields.ReadsPlain.reflection
#print axioms OriginalFields.ReadsPlain.modulo

end OriginalFields
end
