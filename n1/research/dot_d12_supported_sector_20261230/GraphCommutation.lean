import ExtensionAlgebra
import Mathlib.Analysis.InnerProductSpace.Continuous

open Set Filter
open scoped Topology
namespace DotD12Graph

variable {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [AddCommGroup W] [Module ℂ W]

/-- A local operator is continuous as a map from its energy graph norm,
without asserting it is bounded on the original Hilbert norm. -/
noncomputable def graphOperator (A : V →ₗ[ℂ] H) (C : ℝ)
    (h : ∀ v, ‖A v‖ ≤ C * ‖v‖) : V →L[ℂ] H :=
  A.mkContinuous C h

theorem graphOperator_read (A : V →ₗ[ℂ] H) (C : ℝ)
    (h : ∀ v, ‖A v‖ ≤ C * ‖v‖) (v : V) :
    graphOperator A C h v = A v := rfl

/-- Sectors Theorem 2(b), Products and adjoints: the graph norm bound
and dense original polynomial orbit promote the core commutation to
the entire common energy domain. -/
theorem graph_commutes
    (eval : W → V) (hd : DenseRange eval)
    (A : V →ₗ[ℂ] H) (ZV : V →ₗ[ℂ] V) (Z : H →L[ℂ] H)
    (C D : ℝ) (hA : ∀ v, ‖A v‖ ≤ C * ‖v‖)
    (hZV : ∀ v, ‖ZV v‖ ≤ D * ‖v‖)
    (hcore : ∀ w, Z (A (eval w)) = A (ZV (eval w))) :
    ∀ v, Z (A v) = A (ZV v) := by
  let a := graphOperator A C hA
  let z := ZV.mkContinuous D hZV
  have hm : ∀ x ∈ Set.range eval, Z (A x) = A (ZV x) := by
    intro x hx
    obtain ⟨w,rfl⟩ := hx
    exact hcore w
  have hclosed : IsClosed {x : V | Z (A x) = A (ZV x)} :=
    isClosed_eq (Z.continuous.comp a.continuous) (a.continuous.comp z.continuous)
  intro v
  exact hd.induction hm hclosed v

/-- The lift preserves the actual original vector embedding; if the
graph-coordinate embedding is injective then such a lift is unique. -/
theorem graph_lift_unique (ι : V →L[ℂ] H) (hi : Function.Injective ι)
    (Z : H →L[ℂ] H) (L R : V →ₗ[ℂ] V)
    (hL : ∀ v, ι (L v) = Z (ι v)) (hR : ∀ v, ι (R v) = Z (ι v)) :
    L = R := by
  ext v
  apply hi
  rw [hL,hR]

/-- Closed graph extension for a charge: if the original closed graph
is compatible with Z on a core and approximated in the two coordinates
by the same core sequence, compatibility follows on the full graph. -/
theorem closed_graph_commutes (G : Set (H × H)) (hG : IsClosed G)
    (Z : H →L[ℂ] H) (core : Set (H × H))
    (hcore : ∀ p ∈ core, (Z p.1,Z p.2) ∈ G)
    (hd : G ⊆ closure core) :
    ∀ p ∈ G, (Z p.1,Z p.2) ∈ G := by
  have hclosed : IsClosed {p : H × H | (Z p.1,Z p.2) ∈ G} :=
    hG.preimage ((Z.continuous.comp continuous_fst).prodMk (Z.continuous.comp continuous_snd))
  intro p hp
  exact closure_minimal hcore hclosed (hd hp)

/-- If the closed graph is single valued, the same compatibility gives
the actual charge value after Z, not only existential domain membership. -/
theorem closed_graph_charge (G : Set (H × H)) (hG : IsClosed G)
    (Z : H →L[ℂ] H) (core : Set (H × H))
    (hcore : ∀ p ∈ core, (Z p.1,Z p.2) ∈ G)
    (hd : G ⊆ closure core) (hfun : ∀ x y z, (x,y) ∈ G → (x,z) ∈ G → y = z)
    {v qv qZv : H} (hv : (v,qv) ∈ G) (hzv : (Z v,qZv) ∈ G) :
    qZv = Z qv :=
  hfun _ _ _ hzv (closed_graph_commutes G hG Z core hcore hd (v,qv) hv)

end DotD12Graph
#print axioms DotD12Graph.graphOperator_read
#print axioms DotD12Graph.graph_commutes
#print axioms DotD12Graph.graph_lift_unique
#print axioms DotD12Graph.closed_graph_commutes
#print axioms DotD12Graph.closed_graph_charge

namespace DotD12Graph
variable {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [AddCommGroup W] [Module ℂ W]

/-- If the graph norm is the original energy-coordinate norm and the
lift commutes with that coordinate, its bound is inherited from Z. -/
theorem graph_bound_from_energy
    (energy : V → H) (ZV : V →ₗ[ℂ] V) (Z : H →L[ℂ] H)
    (hn : ∀ v, ‖energy v‖ = ‖v‖)
    (he : ∀ v, energy (ZV v) = Z (energy v)) :
    ∀ v, ‖ZV v‖ ≤ ‖Z‖ * ‖v‖ := by
  intro v
  rw [← hn (ZV v), he, ← hn v]
  exact Z.le_opNorm (energy v)

/-- The common graph norm estimate, energy commutation and actual
core word identity together give full graph-domain commutation. -/
theorem graph_commutes_from_energy (eval : W → V) (hd : DenseRange eval)
    (A : V →ₗ[ℂ] H) (ZV : V →ₗ[ℂ] V) (Z : H →L[ℂ] H)
    (energy : V → H) (C : ℝ)
    (hn : ∀ v, ‖energy v‖ = ‖v‖)
    (he : ∀ v, energy (ZV v) = Z (energy v))
    (hA : ∀ v, ‖A v‖ ≤ C * ‖energy v‖)
    (hcore : ∀ w, Z (A (eval w)) = A (ZV (eval w))) :
    ∀ v, Z (A v) = A (ZV v) := by
  exact graph_commutes eval hd A ZV Z C ‖Z‖
    (fun v => by simpa only [hn] using hA v)
    (graph_bound_from_energy energy ZV Z hn he) hcore

end DotD12Graph
#print axioms DotD12Graph.graph_bound_from_energy
#print axioms DotD12Graph.graph_commutes_from_energy
