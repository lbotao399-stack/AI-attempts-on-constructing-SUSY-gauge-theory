import EbWClaim
import EbTransfer

/-! Graph approximation by finite combinations of atoms. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate
variable {T : Theory} {I J : Type} {E : I → T.U.smooth}

theorem read_atom (E : I → T.U.smooth) (i : I) : read E (atom i) = E i := by
  simp only [read,atom,Finsupp.linearCombination_single,one_smul]

def Near (E : I → T.U.smooth) (l : Filter J) (x : J → I →₀ ℂ) (v : T.U.smooth) : Prop :=
  ∀ k, Tendsto (fun n => (T.U.energy k (read E (x n)) : T.H)) l (𝓝 (T.U.energy k v : T.H))

theorem constant (E : I → T.U.smooth) (x : I →₀ ℂ) :
    Near E atTop (fun _ : ℕ => x) (read E x) := fun _ => tendsto_const_nhds

theorem near_of_graph {x : ℕ → I →₀ ℂ} {v : T.U.smooth}
    (h : Converges T (fun n => read E (x n)) v) : Near E atTop x v := by
  intro k
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [map_sub,Submodule.coe_sub,norm_sub_rev (T.U.energy k v : T.H)] using h k

theorem near_exists (h : Core T (Submodule.span ℂ (Set.range E))) (v : T.U.smooth) :
    ∃ x : ℕ → I →₀ ℂ, Near E atTop x v := by
  obtain ⟨u,j,c⟩ := h v
  have d (n : ℕ) : ∃ x, read E x = u n := by
    change u n ∈ LinearMap.range (Finsupp.linearCombination ℂ E)
    rw [Finsupp.range_linearCombination]
    exact j n
  choose x hx using d
  refine ⟨x,near_of_graph ?_⟩
  simp only [hx]
  exact c

theorem Near.add {l : Filter J} {x y : J → I →₀ ℂ} {v w : T.U.smooth}
    (h : Near E l x v) (g : Near E l y w) : Near E l (fun n => x n + y n) (v+w) := by
  intro k
  simp only [map_add,Submodule.coe_add]
  exact (h k).add (g k)

theorem Near.smul {l : Filter J} {x : J → I →₀ ℂ} {v : T.U.smooth}
    (h : Near E l x v) (c : ℂ) : Near E l (fun n => c • x n) (c • v) := by
  intro k
  simp only [map_smul,Submodule.coe_smul_of_tower]
  exact (h k).const_smul c

theorem Near.reindex {l : Filter J} {x : J → I →₀ ℂ} {v : T.U.smooth} {A : Type}
    {r : Filter A} {p : A → J} (h : Near E l x v) (a : Tendsto p r l) :
    Near E r (fun n => x (p n)) v := fun k => (h k).comp a

#print axioms WordEstimate.read_atom
#print axioms WordEstimate.Near
#print axioms WordEstimate.constant
#print axioms WordEstimate.near_of_graph
#print axioms WordEstimate.near_exists
#print axioms WordEstimate.Near.add
#print axioms WordEstimate.Near.smul
#print axioms WordEstimate.Near.reindex
end WordEstimate
