import EbWTimeAtom

/-! Extend the time relation separately from each finite span. No derivative
stability of that span is required. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate
variable {T : Theory} {I : Type} {E : I → T.U.smooth} {K : Kernel T I} {B : MatrixForm T}

theorem weak_time (h : Core T (Submodule.span ℂ (Set.range E))) (b : Matches E K B)
    (p : ∀ V, ∃ N m, Bilateral T B V N m) (a : AtomicTime E K) : WeakTime T B := by
  intro V f v w
  obtain ⟨x,hx⟩ := near_exists h v
  obtain ⟨y,hy⟩ := near_exists h w
  have l := graph_of_near hx
  have r := graph_of_near hy
  obtain ⟨N,m,e⟩ := p V
  have c (z : I →₀ ℂ) : Relation B V f (read E z) w := by
    have t := bra_limit e r f 1 (read E z)
    have d := (bra_limit e r f 0 (T.U.energy 1 (read E z))).add
      ((bra_limit e r (dt 0 f) 0 (read E z)).const_mul Complex.I)
    exact tendsto_nhds_unique (t.congr (fun n => on_span V f (atoms b p a V f) z (y n))) d
  have t := ket_limit e l f 0 (T.U.energy 1 w)
  have d := (ket_limit e l f 1 w).add ((ket_limit e l (dt 0 f) 0 w).const_mul Complex.I)
  exact tendsto_nhds_unique (t.congr (fun n => c (x n))) d

#print axioms WordEstimate.weak_time
end WordEstimate
