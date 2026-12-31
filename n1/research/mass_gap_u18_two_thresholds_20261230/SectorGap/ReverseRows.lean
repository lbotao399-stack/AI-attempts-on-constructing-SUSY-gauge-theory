import SectorGap.ReverseLaw
import SectorGap.DipoleNames

/-!
# A finite table at each classical weight

The first sixteen rows give the stress tensor with both
improvements. The other rows read the four mixed brackets for
a basis of the entire subspace through weight k. Each table uses
one real multiplier for both sets of rows.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes
namespace SectorGap.ReverseWard
open Dipole

abbrev Axis (k : ℕ) := Fin (Module.finrank ℂ (Label.dim k))
abbrev Row (k : ℕ) := Stress ⊕ (Axis k × PairIndex)
def generator (k : ℕ) (i : Axis k) : Label := Module.finBasis ℂ (Label.dim k) i

theorem count (k : ℕ) :
    Fintype.card (Row k) = 16 + Module.finrank ℂ (Label.dim k) * 4 := by
  simp [Row,Stress,Axis,PairIndex]

def target (o : Ops) (n : Names) (k : ℕ) : Row k → Label :=
  Sum.elim (stressColumn o n)
    (fun (i,α,β) => ∑ ν, tm ν α β • o.der ν (generator k i))

def column (n : Names) (k : ℕ) : Row k → Label :=
  Sum.elim (stressTarget n)
    (fun (i,α,β) => n.δb β (n.δ α (generator k i)) + n.δ α (n.δb β (generator k i)))

def Table (o : Ops) (n : Names) (M : Mixture) (k : ℕ) (b : ℝ) : Prop :=
  ∀ i, M.read (target o n k i) = (b : ℂ) • M.read (column n k i)

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {n : Names}

theorem decode (B : Built S G o M) (h : HasNames n M) (k : ℕ) (b : ℝ) :
    Table o n M k b ↔
      (∀ β μ α, component M.T β μ α = (b : ℂ) • M.T.δb β (M.T.J μ α)) ∧
      (∀ i α β, M.T.dd α β (M.read (generator k i)) =
        (b : ℂ) • bracket M.T α β (M.read (generator k i))) := by
  simp only [Table,Row,Stress,PairIndex,Sum.forall,Prod.forall,target,column,Sum.elim_inl,
    Sum.elim_inr,stressColumn,stressTarget,map_sum,map_smul,map_add,← B.der,
    named_first B h,named_third B h,h.Θ,h.δb,h.δ,h.J,component,Theory.dd,
    LinearMap.sum_apply,LinearMap.smul_apply,bracket,LinearMap.add_apply,Module.End.mul_apply]

theorem complete_table (B : Built S G o M) (h : HasNames n M) (k : ℕ) (b : ℝ) :
    Table o n M k b ↔ ∀ V ∈ Label.dim k, At M.T (M.read V) b := by
  rw [decode B h]
  constructor
  · rintro ⟨u,v⟩ V hV
    refine ⟨u, fun α β => ?_⟩
    let r := M.read.comp (Label.dim k).subtype
    have eq : (M.T.dd α β).comp r = ((b : ℂ) • bracket M.T α β).comp r :=
      (Module.finBasis ℂ (Label.dim k)).ext fun i => v i α β
    exact DFunLike.congr_fun eq (⟨V,hV⟩ : Label.dim k)
  intro t
  exact ⟨(t 0 (Submodule.zero_mem _)).1,
    fun i => (t (generator k i) (Module.finBasis ℂ (Label.dim k) i).property).2⟩

end SectorGap.ReverseWard

#print axioms SectorGap.ReverseWard.count
#print axioms SectorGap.ReverseWard.decode
#print axioms SectorGap.ReverseWard.complete_table
