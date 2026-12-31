import OrderedIndex.Glue

/-! Matching an old row by a row of the exact prescribed character. Null classes are kept at the same dimension. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
open LatticeDag.OneMap
namespace OrderedIndex

variable {tr : Trajectory} {S : Renormalization tr} {z : ℂ} {n : ℕ}
    {Z : Submodule ℂ Fam} {X : Fam} {V : Label}

theorem follow (a : Aligned S) (t : ∀ F ∈ Z, familyQuarter F ∈ Z)
    (x : familyQuarter X - z • X ∈ Z) (h : X - fam S V ∈ Z) :
    z • X - fam S (lQuarter V) ∈ Z := by
  have e := Z.sub_mem (t _ h) x
  rw [map_sub,sub_sub_sub_cancel_left] at e
  rw [(aligned_iff _).mp a]
  exact e

theorem follow_smul (a : Aligned S) (t : ∀ F ∈ Z, familyQuarter F ∈ Z)
    (x : familyQuarter X - z • X ∈ Z) (u : ℂ) (h : u • X - fam S V ∈ Z) :
    (z*u) • X - fam S (lQuarter V) ∈ Z := by
  rw [← smul_smul]
  exact follow a t (by rw [map_smul, smul_comm z]; simpa only [smul_sub] using Z.smul_mem u x) h

theorem lift_requested (a : Aligned S) (t : ∀ F ∈ Z, familyQuarter F ∈ Z)
    (r : Root z) (x : familyQuarter X - z • X ∈ Z) (v : V ∈ Label.dim n)
    (h : X - fam S V ∈ Z) :
    ∃ W ∈ Label.dim n, lQuarter W = z • W ∧ X - fam S W ∈ Z := by
  refine ⟨(4:ℂ)⁻¹ • project z V,Submodule.smul_mem _ _ (project_dim n z v),
    by rw [map_smul, eigen r, smul_comm],?_⟩
  have h₁ := follow a t x h
  have h₂ := follow_smul a t x z h₁
  have h₃ := follow_smul a t x (z*z) h₂
  have b := Z.smul_mem (4:ℂ)⁻¹
    (Z.add_mem (Z.add_mem (Z.add_mem h (Z.smul_mem (z^3) h₁)) (Z.smul_mem (z^2) h₂)) (Z.smul_mem z h₃))
  rw [smul_sub, smul_smul, ← pow_succ, r.four, one_smul, smul_sub (z^2),
    smul_smul, ← pow_two, ← pow_add, r.four, one_smul, smul_sub z,
    smul_smul, show z * (z * z^2) = 1 by convert r.four using 1; ring, one_smul] at b
  convert b using 1
  simp only [project,map_smul,map_add]
  module

end OrderedIndex

#print axioms OrderedIndex.follow
#print axioms OrderedIndex.follow_smul
#print axioms OrderedIndex.lift_requested
