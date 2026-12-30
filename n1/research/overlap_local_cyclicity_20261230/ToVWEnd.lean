import ToVWGap
import ToVAZero

/-! On the localized real-time hull, each sandwiched insertion acts internally. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues InsertionEstimate FieldReconstruction EuclideanTotal
namespace SharpCyclic
variable {T : Theory} {I : Type} {E : I → T.U.smooth} {A : MatrixForm T} {F : OperatorField T}
  {B : T.U.BorelCalculus} {Z : T.L} {f : Test} {s t : ℝ} {R : T.H →L[ℂ] T.H}

theorem sandwich_mem (vac : ∀ x, T.U.trans x T.Ω = T.Ω)
    (q : TraceZero A) (b : SharpBound A) (plane : PlaneField E A F)
    (h : 0 < s) (k : 0 < t) (r : Sandwich B A Z f s t R)
    {x : T.H} (hx : x ∈ hull (withField T F)) : R x ∈ hull (withField T F) := by
  apply orthogonal (T := withField T F)
  intro y hy
  rw [(sandwich_eq h k).mp r x y]
  exact trace_zero vac q b plane _ _ _ _
    (symbol_mem (translates vac plane) B (heat_bdd h.le) hx) (heat_orth B vac plane k hy)

theorem hull_operator : HullClaim := by
  intro T I E A F B vac q b plane Z f s t h k
  obtain ⟨R,r,u⟩ := sandwich B b Z f h k
  exact ⟨R,⟨r,regularized b h k r,fun _ => sandwich_mem vac q b plane h k r⟩,fun U a => u U a.1⟩

#print axioms SharpCyclic.sandwich_mem
#print axioms SharpCyclic.hull_operator
end SharpCyclic
