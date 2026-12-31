import FrameRotations.Columns

/-! The pairs of operators whose columns converge in the specified coordinates form a linear subspace closed under composition. The coordinates themselves need no uniform bound. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (J : ℕ → V ≃ₗ[ℂ] W)

def transported (A : Module.End ℂ V) (i : ℕ) : Module.End ℂ W :=
  (J i).toLinearMap ∘ₗ A ∘ₗ (J i).symm.toLinearMap

def graph : Submodule ℂ (Module.End ℂ V × Module.End ℂ W) where
  carrier := {p | Columns (transported J p.1) p.2}
  zero_mem' := by
    intro j
    simp [transported]
  add_mem' := by
    intro p q hp hq j
    simpa only [transported,LinearMap.comp_apply,LinearMap.add_apply,map_add,
      Prod.fst_add,Prod.snd_add] using (hp j).add (hq j)
  smul_mem' := by
    intro z p hp j
    simpa only [transported,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,
      Prod.smul_fst,Prod.smul_snd] using (hp j).const_smul z

theorem graph_one : (1,1) ∈ graph J := by
  intro j
  simp [transported]

theorem graph_mul {p q : Module.End ℂ V × Module.End ℂ W}
    (a : p ∈ graph J) (b : q ∈ graph J) : p*q ∈ graph J := by
  intro j
  have t := columns (f := transported J p.1) (L := p.2) a tendsto_id
    (v := fun i => transported J q.1 i (Module.finBasis ℂ W j))
    (x := q.2 (Module.finBasis ℂ W j)) (b j)
  simpa only [id_eq,Prod.fst_mul,Prod.snd_mul,transported,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,Module.End.mul_apply] using t

def passes (ρ : G →* Module.End ℂ V) (σ : G →* Module.End ℂ W) : Submonoid G where
  carrier := {g | (ρ g,σ g) ∈ graph J}
  one_mem' := by change (ρ 1,σ 1) ∈ graph J; rw [map_one,map_one]; exact graph_one J
  mul_mem' := by
    intro g h a b
    change (ρ (g*h),σ (g*h)) ∈ graph J
    rw [map_mul,map_mul]
    exact graph_mul J (p := (ρ g,σ g)) (q := (ρ h,σ h)) a b

end FrameRotations

#print axioms FrameRotations.graph_one
#print axioms FrameRotations.graph_mul
