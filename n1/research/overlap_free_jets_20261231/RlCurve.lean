import RnkProbe

/-!
# Polynomial curves in an algebra with noncommuting coefficients
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open Polynomial
variable {B : Type} [Ring B] [Algebra ℂ B]

def complexCurves (B : Type) [Ring B] [Algebra ℂ B] : Submodule ℂ (ℂ → B) :=
  Submodule.span ℂ {z | ∃ (p : Polynomial ℂ) (v : B), z = fun c => p.eval c • v}

theorem ccurve_const (v : B) : (fun _ : ℂ => v) ∈ complexCurves B := by
  refine Submodule.subset_span ⟨1,v,?_⟩
  funext c
  rw [eval_one,one_smul]

theorem ccurve_mul {x y : ℂ → B} (hx : x ∈ complexCurves B) (hy : y ∈ complexCurves B) :
    x * y ∈ complexCurves B := by
  have h := Submodule.mul_mem_mul hx hy
  rw [complexCurves,Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_,⟨p,v,rfl⟩,_,⟨q,w,rfl⟩,rfl⟩
  refine ⟨p*q,v*w,?_⟩
  funext c
  change (p.eval c • v) * (q.eval c • w) = _
  rw [eval_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem scalar_curve {x : ℂ → B} (h : x ∈ complexCurves B) (l : Module.Dual ℂ B) :
    ∃ p : Polynomial ℂ, ∀ c, l (x c) = p.eval c := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p,v,rfl⟩ := hy
    exact ⟨p * C (l v),fun c => by rw [map_smul,smul_eq_mul,eval_mul,eval_C]⟩
  | zero => exact ⟨0,fun _ => by rw [Pi.zero_apply,map_zero,eval_zero]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨p,a⟩ := hx
    obtain ⟨q,b⟩ := hy
    exact ⟨p+q,fun c => by rw [Pi.add_apply,map_add,a,b,eval_add]⟩
  | smul a _ _ hx =>
    obtain ⟨p,b⟩ := hx
    exact ⟨C a * p,fun c => by rw [Pi.smul_apply,map_smul,smul_eq_mul,b,eval_mul,eval_C]⟩

theorem ccurve_zero {x : ℂ → B} (h : x ∈ complexCurves B) (z : ∀ t : ℝ, x (t : ℂ) = 0) (c : ℂ) :
    x c = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l => ?_
  obtain ⟨p,a⟩ := scalar_curve h l
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨t,rfl⟩
    change p.eval (t : ℂ) = 0
    rw [← a,z,map_zero]
  rw [a,hp,eval_zero]

#print axioms LinearJets.complexCurves
#print axioms LinearJets.ccurve_const
#print axioms LinearJets.ccurve_mul
#print axioms LinearJets.scalar_curve
#print axioms LinearJets.ccurve_zero
end LinearJets
