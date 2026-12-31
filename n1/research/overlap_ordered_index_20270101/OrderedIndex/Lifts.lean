import OrderedIndex.Double

/-! Exact simultaneous symmetrization at one dimension. Only the reflection and quarter errors are tested in the vanishing subspace. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
open LatticeDag.OneMap
namespace OrderedIndex

variable {tr : Trajectory} {n : ℕ} {R : Renormalization tr} {Z : Submodule ℂ Fam}

def commutesMod (R : Renormalization tr) (n : ℕ) (Z : Submodule ℂ Fam) : Prop :=
  ∀ V ∈ Label.dim n, fam R (lQuarter V) - familyQuarter (fam R V) ∈ Z

theorem parity_stable (q : ∀ F ∈ Z, familyQuarter F ∈ Z) : ∀ F ∈ Z, fpar F ∈ Z := by
  intro F h
  rw [← family_square]
  exact q _ (q _ h)

theorem parity_mod (q : ∀ F ∈ Z, familyQuarter F ∈ Z) (c : commutesMod R n Z) :
    ∀ V ∈ Label.dim n, fam R (lpar V) - fpar (fam R V) ∈ Z := by
  intro V h
  have a := Z.add_mem (c _ (lQuarter_dim n V h)) (q _ (c _ h))
  rw [map_sub,sub_add_sub_cancel, LatticeCharacter.square,family_square] at a
  exact a

theorem averaged_mod {S : Renormalization tr} (q : ∀ F ∈ Z, familyQuarter F ∈ Z)
    (c : commutesMod R n Z) (e : ∀ V ∈ Label.dim n, fam S V - fam R V ∈ Z) :
    ∀ V ∈ Label.dim n, fam (halfTurnMean S) V - fam R V ∈ Z := by
  intro V h
  have h₃ := lQuarter_dim n _ (lQuarter_dim n _ (lQuarter_dim n _ h))
  have a := Z.sub_mem (q _ (e _ h₃)) (c _ h₃)
  rw [map_sub,lQuarter_four,sub_sub_sub_cancel_right] at a
  rw [family_mean, ← one_div]
  exact mean_mem (e V h) a

theorem lift_one (n : ℕ) (R : Renormalization tr) (Z : Submodule ℂ Fam)
    (s : ∀ μ, ∀ F ∈ Z, frefl μ F ∈ Z) (q : ∀ F ∈ Z, familyQuarter F ∈ Z)
    (e : ∀ μ, ∀ V ∈ Label.dim n, fam R (lrefl μ V) - frefl μ (fam R V) ∈ Z)
    (c : commutesMod R n Z) :
    ∃ M : Label →ₗ[ℂ] Fam, (IsRen tr M ∧ ∀ V ∈ Label.dim n, M V - fam R V ∈ Z) ∧
      (∀ μ V, M (lrefl μ V) = frefl μ (M V)) ∧ ∀ V, M (lQuarter V) = familyQuarter (M V) := by
  obtain ⟨M,⟨r,t⟩,a,b⟩ := exists_sym n R Z s (parity_stable q) e (parity_mod q c)
  obtain ⟨S,rfl⟩ := r.exists_ren
  have cov : Covariant S := ⟨a,b⟩
  exact ⟨fam (halfTurnMean S),⟨isRen_fam _,averaged_mod q c t⟩,
    mean_reflection cov,mean_quarter cov⟩

end OrderedIndex

#print axioms OrderedIndex.parity_stable
#print axioms OrderedIndex.parity_mod
#print axioms OrderedIndex.averaged_mod
#print axioms OrderedIndex.lift_one
