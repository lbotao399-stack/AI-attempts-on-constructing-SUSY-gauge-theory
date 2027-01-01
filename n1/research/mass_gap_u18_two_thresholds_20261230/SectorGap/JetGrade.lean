import SectorGap.BlockBridge

/-!
# Homogeneous words with one order for all fermion derivatives

The canonical order is 0,1,2,3. Curvature factors are unrestricted.
The order is imposed on each factor independently of its color.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
open SectorGap.LocalOrder.Blocks
namespace SectorGap.LocalOrder.Jets

def canonical (ds : Dirs) := chain axes (fun μ => ds.count μ)

def Standard : Letter → Prop
  | .gluino ds _ => ds = canonical ds
  | .curv _ _ _ => True

theorem canonical_perm (ds : Dirs) : (canonical ds).Perm ds := by
  exact List.perm_iff_count.mpr (repetitions axes _ (List.Perm.refl _))

theorem canonical_fixed (ds : Dirs) : canonical ds = canonical (canonical ds) := by
  unfold canonical
  simp_rw [repetitions axes _ (List.Perm.refl axes)]

theorem aligned {p q : Letter} (hp : Standard p) (hq : Standard q) : Wick.aligned p q := by
  cases p <;> cases q <;> try exact trivial
  exact ⟨axes,List.Perm.refl _,hp,hq⟩

theorem grouped {l : List Factor} (h : ∀ p ∈ l, Standard p.1) : Wick.Grouped l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p l ih =>
    have k : ∀ q ∈ l, Standard q.1 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact List.pairwise_cons.mpr ⟨fun q hq => aligned (h p List.mem_cons_self) (k q hq),ih k⟩

def grade (m : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, wordWeight l = m ∧ (∀ p ∈ l, Standard p.1) ∧ P = word l}

theorem grade_one : (1 : Raw) ∈ grade 0 := Submodule.subset_span ⟨[],rfl,by simp,rfl⟩

theorem grade_letter (p : Factor) (h : Standard p.1) :
    FreeAlgebra.ι ℂ p ∈ grade p.1.weight :=
  Submodule.subset_span ⟨[p],by simp [wordWeight],by simpa using h,(word_one p).symm⟩

theorem grade_mul {m n : ℕ} {P Q : Raw} (h : P ∈ grade m) (k : Q ∈ grade n) :
    P * Q ∈ grade (m+n) := by
  have a := Submodule.mul_mem_mul h k
  unfold grade at a
  rw [Submodule.span_mul_span] at a
  refine Submodule.span_mono ?_ a
  rintro _ ⟨_,⟨l,rfl,s,rfl⟩,_,⟨u,rfl,t,rfl⟩,rfl⟩
  refine ⟨l ++ u,by simp [wordWeight],?_,(word_append l u).symm⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (s p) (t p)

theorem grade_grouped (m : ℕ) : grade m ≤ Wick.groupedSpace := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,_,s,rfl⟩
  exact Submodule.subset_span ⟨l,grouped s,rfl⟩

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.canonical_perm
#print axioms SectorGap.LocalOrder.Jets.grade_mul
#print axioms SectorGap.LocalOrder.Jets.grade_grouped
