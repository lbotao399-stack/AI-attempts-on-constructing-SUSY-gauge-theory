import XuGap.SpinPolynomial

/-! Polynomial continuation along a single complex parameter with values in the algebraic field space. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

open Polynomial

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def linePolynomial (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], ∀ z, f z = p.eval z

theorem linePolynomial.constant (a : ℂ) : linePolynomial (fun _ => a) :=
  ⟨C a, fun _ => (eval_C).symm⟩

theorem linePolynomial.parameter : linePolynomial (fun t => t) :=
  ⟨X, fun _ => (eval_X).symm⟩

variable {f g : ℂ → ℂ}

theorem linePolynomial.add (hf : linePolynomial f) (hg : linePolynomial g) :
    linePolynomial (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun t => by simp only [hp,hq,eval_add]⟩

theorem linePolynomial.mul (hf : linePolynomial f) (hg : linePolynomial g) :
    linePolynomial (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun t => by simp only [hp,hq,eval_mul]⟩

theorem linePolynomial.pow (hf : linePolynomial f) (n : ℕ) :
    linePolynomial (fun t => f t ^ n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^n, fun t => by simp only [hp,eval_pow]⟩

theorem linePolynomial.sum {I : Type} (s : Finset I) (h : I → ℂ → ℂ)
    (a : ∀ i, linePolynomial (h i)) : linePolynomial (fun t => ∑ i ∈ s, h i t) := by
  choose p hp using a
  exact ⟨∑ i ∈ s, p i, fun t => by simp only [hp,eval_finset_sum]⟩

theorem linePolynomial.real_ext (hf : linePolynomial f) (hg : linePolynomial g)
    (h : ∀ t : ℝ, f t = g t) (z : ℂ) : f z = g z := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have hz : p - q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨t,_,rfl⟩
    change eval (t:ℂ) (p-q) = 0
    rw [eval_sub,← hp,← hq,h,sub_self]
  rw [hp,hq,sub_eq_zero.mp hz]

def fieldPolynomial (v : ℂ → V) : Prop :=
  ∀ k : V →ₗ[ℂ] ℂ, linePolynomial fun z => k (v z)

variable {x y : ℂ → V}

theorem fieldPolynomial.constant (a : V) : fieldPolynomial fun _ => a :=
  fun k => linePolynomial.constant (k a)

theorem fieldPolynomial.add (hx : fieldPolynomial x) (hy : fieldPolynomial y) :
    fieldPolynomial (fun z => x z + y z) := by
  intro k
  simp only [map_add]
  exact (hx k).add (hy k)

theorem fieldPolynomial.map (hx : fieldPolynomial x) (L : Module.End ℂ V) :
    fieldPolynomial (fun z => L (x z)) := fun k => hx (k.comp L)

theorem fieldPolynomial.scale (hx : fieldPolynomial x) (hf : linePolynomial f) :
    fieldPolynomial (fun z => f z • x z) := by
  intro k
  simp only [map_smul,smul_eq_mul]
  exact hf.mul (hx k)

theorem fieldPolynomial.real_ext (hx : fieldPolynomial x) (hy : fieldPolynomial y)
    (h : ∀ t : ℝ, x t = y t) (z : ℂ) : x z = y z := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro k
  rw [map_sub,sub_eq_zero]
  exact (hx k).real_ext (hy k) (fun t => congrArg k (h t)) z

#print axioms XuGap.NativeSchwartz.linePolynomial
#print axioms XuGap.NativeSchwartz.linePolynomial.constant
#print axioms XuGap.NativeSchwartz.linePolynomial.parameter
#print axioms XuGap.NativeSchwartz.linePolynomial.add
#print axioms XuGap.NativeSchwartz.linePolynomial.mul
#print axioms XuGap.NativeSchwartz.linePolynomial.pow
#print axioms XuGap.NativeSchwartz.linePolynomial.sum
#print axioms XuGap.NativeSchwartz.linePolynomial.real_ext
#print axioms XuGap.NativeSchwartz.fieldPolynomial
#print axioms XuGap.NativeSchwartz.fieldPolynomial.constant
#print axioms XuGap.NativeSchwartz.fieldPolynomial.add
#print axioms XuGap.NativeSchwartz.fieldPolynomial.map
#print axioms XuGap.NativeSchwartz.fieldPolynomial.scale
#print axioms XuGap.NativeSchwartz.fieldPolynomial.real_ext
end XuGap.NativeSchwartz
