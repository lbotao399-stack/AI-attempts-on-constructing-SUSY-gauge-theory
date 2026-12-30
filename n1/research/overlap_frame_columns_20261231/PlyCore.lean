import AvFinite
import Recon.Proof.FreeTools

/-!
# Vector-valued polynomial families without a topology on the coefficient space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def families (V : Type*) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (GroupPair → V) :=
  Submodule.span ℂ {z | ∃ (p : GroupPair → ℂ) (v : V), Pol p ∧ z = fun g => p g • v}

theorem pure_family {p : GroupPair → ℂ} (h : Pol p) (v : V) :
    (fun g => p g • v) ∈ families V :=
  Submodule.subset_span ⟨p,v,h,rfl⟩

theorem const_family (v : V) : (fun _ : GroupPair => v) ∈ families V := by
  simpa using pure_family (Pol.const 1) v

theorem linear_family {x : GroupPair → V} (h : x ∈ families V) (L : V →ₗ[ℂ] W) :
    (fun g => L (x g)) ∈ families W := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,v,hp,rfl⟩ := hz
    simp only [map_smul]
    exact pure_family hp _
  | zero => simpa only [Pi.zero_apply,map_zero] using const_family (0 : W)
  | add _ _ _ _ a b =>
    simp only [Pi.add_apply,map_add]
    exact add_mem a b
  | smul c _ _ a =>
    simp only [Pi.smul_apply,map_smul]
    exact Submodule.smul_mem _ c a

theorem times_family {A : Type*} [Ring A] [Algebra ℂ A] {x y : GroupPair → A}
    (a : x ∈ families A) (b : y ∈ families A) : x * y ∈ families A := by
  have h := Submodule.mul_mem_mul a b
  rw [families,Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_,⟨p,v,hp,rfl⟩,_,⟨q,w,hq,rfl⟩,rfl⟩
  refine ⟨_,v*w,hp.mul hq,?_⟩
  funext g
  change p g • v * q g • w = (p g * q g) • (v*w)
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

theorem scalar_family {x : GroupPair → ℂ} (h : x ∈ families ℂ) : Pol x := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,v,hp,rfl⟩ := hz
    exact hp.mul (Pol.const v)
  | zero => exact Pol.const 0
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact (Pol.const c).mul a

#print axioms FrameRotation.families
#print axioms FrameRotation.pure_family
#print axioms FrameRotation.const_family
#print axioms FrameRotation.linear_family
#print axioms FrameRotation.times_family
#print axioms FrameRotation.scalar_family
end FrameRotation
