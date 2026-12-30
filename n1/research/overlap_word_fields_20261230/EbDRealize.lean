import EbDClaim
import EbWEnd
import FdBuildEnd

/-! All output orders, with a single fixed shift in the input exponent. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate
namespace WordShift
variable {T : Theory} {I : Type}

theorem realize (B : T.U.BorelCalculus) {E : I → T.U.smooth} {K : Kernel T I}
    (s : T.U.SpectrumIn forwardCone) (h : Core T (Submodule.span ℂ (Set.range E)))
    (p : FiniteBound E K) (a : AtomicTime E K) : Realization E K := by
  obtain ⟨b,⟨z,g⟩,_⟩ := WordEstimate.extend E K h p
  have t := weak_time h z g a
  have k : ∀ V, ∃ N, ∀ j, GraphOrder T b V N j := by
    intro V
    obtain ⟨N,m,d⟩ := g V
    exact ⟨N+m,order s t V N m d⟩
  refine ⟨b,⟨z,t,k,all_orders_field B b t k⟩,fun c u => ?_⟩
  refine WordEstimate.unique h u.1 z (fun V => ?_) g
  obtain ⟨N,d⟩ := zero_graph u.2.2.1 V
  exact ⟨N,0,d⟩

#print axioms WordShift.realize
end WordShift
