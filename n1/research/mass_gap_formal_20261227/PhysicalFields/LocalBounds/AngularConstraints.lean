import LocalBounds.EntireTuple
import Mathlib.Analysis.InnerProductSpace.Adjoint
/-! Linear conditions for the stabilizer of the mean-zero
evaluation. The second intertwiner absorbs the conjugate scalar
arising from adjunction. Neither unitarity nor boundedness of
the real-rapidity action on test forms is required. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {x y : V} {f g : ℂ → V} {z : Z}

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {d : B →ₗ[ℂ] E} {w : E} {F : B →ₗ[ℂ] V}

def Compose.angularConstraints (d : B →ₗ[ℂ] E) (w : E)
    (F : B →ₗ[ℂ] V) : Submodule ℂ (ℂ × (B →ₗ[ℂ] V)) where
  carrier := {p | ∃ (L : Module.End ℂ B) (R S : Module.End ℂ E),
    (∀ b, d (L b) = R (d b)) ∧
    (∀ b, d (LinearMap.adjoint L b) = S (d b)) ∧ R w = p.1 • w ∧
    ∀ b, p.2 b = F (L b)}
  zero_mem' := by
    refine ⟨0,0,0,?_⟩
    simp
  add_mem' := by
    rintro p q ⟨L,R,S,a,b,c,e⟩ ⟨L',R',S',a',b',c',e'⟩
    refine ⟨L+L',R+R',S+S',?_⟩
    simp only [map_add,LinearMap.add_apply,Prod.fst_add,Prod.snd_add,a,a',b,b',c,c',
      e,e',add_smul,and_self,implies_true]
  smul_mem' := by
    rintro k p ⟨L,R,S,a,b,c,e⟩
    refine ⟨k • L,k • R,(starRingEnd ℂ k) • S,?_⟩
    simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,a,b,c,e,smul_smul,and_self,implies_true]

theorem Compose.angular_continue {G : ℂ → B →ₗ[ℂ] V} (ent : entireFields G)
    (compact : ∀ t : ℝ, ∃ (L : Module.End ℂ B) (R S : Module.End ℂ E),
      (∀ b, d (L b) = R (d b)) ∧
      (∀ b, d (LinearMap.adjoint L b) = S (d b)) ∧ R w = w ∧
      ∀ b, G (Complex.I*t) b = F (L b)) (u : ℂ) :
    ∃ (L : Module.End ℂ B) (R S : Module.End ℂ E),
      (∀ b, d (L b) = R (d b)) ∧
      (∀ b, d (LinearMap.adjoint L b) = S (d b)) ∧ R w = w ∧
      ∀ b, G u b = F (L b) := by
  have h : ∀ t : ℝ, ((1:ℂ),G (Complex.I*t)) ∈ angularConstraints d w F := by
    intro t
    obtain ⟨L,R,S,a,b,c,e⟩ := compact t
    exact ⟨L,R,S,a,b,c.trans (one_smul ℂ w).symm,e⟩
  obtain ⟨L,R,S,a,b,c,e⟩ := entire_mem Complex.I_ne_zero (entire_affine ent)
    (angularConstraints d w F) h u
  exact ⟨L,R,S,a,b,c.trans (one_smul ℂ w),e⟩

#print axioms XuGap.Compose.angular_continue
end XuGap
