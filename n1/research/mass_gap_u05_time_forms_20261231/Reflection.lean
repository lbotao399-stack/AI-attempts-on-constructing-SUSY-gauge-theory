import TimeForms.Parity

/-! All five field reflection clauses follow on every matching selection. -/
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

theorem Reads.reflection (r : Reads D S) (g : Grid D) (h : FaceInputs D)
    (a : FieldNodes.PointClauses S P o) (b : Agrees o D) (p : StarParity P o) :
    FieldNodes.ReflectionClauses S P o := by
  have v := r.real h g b
  refine ⟨?_,v,r.bounded g h a b,null_star a p v b h.label,?_⟩
  · intro n c F F' e u
    obtain ⟨t,f,d⟩ := r.form h b c F F' e u
    rw [d,Complex.ofReal_re]
    exact f
  · intro V
    rw [star_twice b h.label,sub_self]
    exact (FieldNodes.null P).zero_mem

theorem reflection_of_selection (g : Grid D) (h : FaceInputs D)
    (q : Near tr (Xi.corrA T) (corrAO (restore D))) (s : LatticeGap.Selection T)
    (a : FieldNodes.PointClauses s.S P o) (b : Agrees o D)
    (p : FieldNodes.RotationClauses P o) : FieldNodes.ReflectionClauses s.S P o :=
  (reads_of_selection q s).reflection g h a b (rotation_parity p)

theorem reflection_at_zero (g : Grid D) (h : FaceInputs D)
    {D₀ : Notes tr} (u : AgreesAtZero (restore D) D₀)
    {R₀ : Renormalization (massless tr)} (z : Near (massless tr) (Xi.corrA R₀) (corrAO D₀.R))
    (s : LatticeGap.Selection R₀)
    (a : FieldNodes.PointClauses s.S P o) (b : Agrees o D)
    (p : FieldNodes.RotationClauses P o) : FieldNodes.ReflectionClauses s.S P o := by
  exact reflection_of_selection g h (contact_match (compare_all u.1 u.2) z) s a b p

#print axioms TimeForms.Reads.reflection
#print axioms TimeForms.reflection_of_selection
#print axioms TimeForms.reflection_at_zero

end TimeForms
end
