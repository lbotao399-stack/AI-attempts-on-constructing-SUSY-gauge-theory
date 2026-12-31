import TimeForms.Descent

/-! All reflection clauses pass to the chosen adjoint, assuming agreement only modulo null fields. -/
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
variable {o' : FieldNodes.Ops} {C : ℝ}

theorem transport (a : FieldNodes.PointClauses S P o) (e : agreesMod o' o P)
    (m : Agrees o' D) (h : FieldNodes.ReflectionClauses S P o') :
    FieldNodes.ReflectionClauses S P o := by
  refine ⟨fun _ => replace_form a e m h,?_,?_,
    fun V v => (e.mem V).mp (h.null_star V v),e.involution h⟩
  · intro u v b t
    have y := equivalent a (reflect_ordered D b) (pair_marks e (reflected m u) t)
    rw [← y]
    exact h.real u _ b (reflected m u)
  intro F F' Ft p s g
  obtain ⟨C,q⟩ := h.bounded F _ Ft p (reflected m F) g
  refine ⟨C,fun t ht => ?_⟩
  have b : FieldNodes.Positive (Ft t) := by
    rw [pushed_eq (g t ht)]
    exact pushed_positive ht p
  rw [replace_bra a e m s (time_doubled D p b)]
  exact q t ht

theorem Full.modulo (u : Full D S) (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (a : FieldNodes.PointClauses S P o) (p : StarParity P o) (e : Compatible D P o) :
    FieldNodes.ReflectionClauses S P o := by
  have t := lattice_matches m e
  have b := lattice_agrees o m
  exact transport a t b (u P (latticeOps o) (lattice_point a) b (lattice_parity t p))

theorem Reads.modulo (r : Reads D S) (g : Grid D) (h : FaceInputs D)
    (a : FieldNodes.PointClauses S P o) (p : FieldNodes.RotationClauses P o)
    (e : Compatible D P o) : FieldNodes.ReflectionClauses S P o :=
  Full.modulo (fun _ _ => r.reflection g h) h.label a (rotation_parity p) e

theorem modulo_leaf {D : Notes Q.tr} (g : Grid D) (h : FaceInputs D)
    (q : Near Q.tr (Xi.corrA Q.R) (corrAO (restore D))) (a : FieldNodes.PointFunctions Q E)
    (b : FieldNodes.AdjointIsReflection E D) (p : FieldNodes.Rotations Q E) :
    FieldNodes.ReflectionPositivity Q E :=
  fun s => (reads_of_selection q s).modulo g h (a s) (p s) (b s)

#print axioms TimeForms.transport
#print axioms TimeForms.Full.modulo
#print axioms TimeForms.Reads.modulo
#print axioms TimeForms.modulo_leaf

end TimeForms
end
