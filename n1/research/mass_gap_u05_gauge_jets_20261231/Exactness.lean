import TensorJets.Action
import TensorJets.Low

/-! # All leading relations and a faithful coefficient prescription -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}

section
open LatticeDag TotalJets
variable {i j k l r a b : Fin 4} {ds : List (Fin 4)} {m t : ℕ}
variable {V W : Label}

/-! The first syzygies on the actual smooth SU(2) quotient. -/

def operators : Operators where
  X := X
  H := H
  X_level i j _ _ h := X_dim i j h
  H_level i _ _ h := H_dim i h
  X_D := X_comm
  H_D := H_comm
  H_N := H_diagonal
  N_N := X_diagonal
  N_up := X_up
  N_down := X_down
  switch i j _ := X_switch i j
  positive := X_positive
  weight _ _ h := X_weight h

theorem syzygies : Syzygies := operators.exactness

theorem relations_equal (n : ℕ) : relations n = generated n :=
  le_antisymm (syzygies n) (generated_le n)

theorem defect_vanish (n : ℕ) : defect n = 0 := syzygies_iff.mp syzygies n

theorem pure_relations : GaugeRelations := reduce_to_gauge.mp syzygies

end

section
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields TotalJets
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ} {m k : ℕ}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {b : Raw →ₗ[ℂ] Label}

/-! Unrestricted derivative-compatible prescriptions with normalized initial columns. -/

theorem complete_seeds (sp : Splits q) (h : Seeds J) :
    ∃! R, Compatible R ∧ OneMap.Covariant R ∧ Matches q J R :=
  syzygies.unique sp h

/-- A choice of representatives on newly independent columns only. -/
structure Normalized (q : ℕ → Module.End ℂ Label) (R : Renormalization tr) : Prop where
  compatible : Compatible R
  covariant : OneMap.Covariant R
  inputs : ∀ n, ∀ V ∈ Label.dim (n+2), q n V = 0 →
    ∃ P, fam R V = plainFam P ∧ V.val = classicalZero.mkQ P

theorem normalize (tr : Trajectory) (sp : Splits q) :
    ∃ R : Renormalization tr, Normalized q R := by
  obtain ⟨J,h,t⟩ := chosen_seeds tr sp
  obtain ⟨R,⟨c,s,x⟩,_⟩ := complete_seeds sp h
  refine ⟨R,c,s,?_⟩
  intro n V g e
  rw [x.new n V g e]
  exact (t n).2 V g e

theorem Normalized.initial (h : Normalized q R) (r : Represents b) (i N : ℕ)
    (v : V ∈ Label.dim (n+2)) (u : q n V = 0) : collapse R b i N V = V := by
  obtain ⟨P,g,w⟩ := h.inputs n _ v u
  rw [collapse_apply,g,plainFam_apply,decode_single,r P V w]
  rfl

theorem Normalized.collapse_eq (h : Normalized q R) (sp : Splits q)
    (r : Represents b) (i N : ℕ) : collapse R b i N = LinearMap.id := by
  have d : Intertwines (collapse R b i N - LinearMap.id) := by
    intro μ V
    simp only [LinearMap.sub_apply,LinearMap.id_apply,map_sub,(h.compatible.collapse b i N) μ]
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro V
  exact closed_zero sp d (fun n V v u => by
    rw [LinearMap.sub_apply,LinearMap.id_apply,h.initial r i N v u,sub_self]) V

theorem Normalized.recover (h : Normalized q R) (sp : Splits q)
    (r : Represents b) (i N : ℕ) (V : Label) : decode b (fam R V i N) = V := by
  rw [← collapse_apply,h.collapse_eq sp r]
  rfl

theorem Normalized.injective (h : Normalized q R) (sp : Splits q) (i N : ℕ) :
    Injective (R.ren i N) := by
  obtain ⟨b,r⟩ := retraction
  exact Function.LeftInverse.injective (show LeftInverse (decode b) (R.ren i N)
    from h.recover sp r i N)

end

#print axioms TensorJets.operators
#print axioms TensorJets.syzygies
#print axioms TensorJets.relations_equal
#print axioms TensorJets.defect_vanish
#print axioms TensorJets.pure_relations
#print axioms TensorJets.complete_seeds
#print axioms TensorJets.Normalized
#print axioms TensorJets.normalize
#print axioms TensorJets.Normalized.initial
#print axioms TensorJets.Normalized.collapse_eq
#print axioms TensorJets.Normalized.recover
#print axioms TensorJets.Normalized.injective

end TensorJets
end
