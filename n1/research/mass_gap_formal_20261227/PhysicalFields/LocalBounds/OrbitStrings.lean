import Mathlib.LinearAlgebra.Eigenspace.Basic
import LocalBounds.RightBrackets
/-! Each string of raised or lowered weight vectors terminates.
The ambient space can be infinite-dimensional. The derivatives
of one orbit still lie in the span of its finitely many fields. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

variable (poly : tensorOrbits A) {m c : ℂ}

theorem Compose.string_span (h : dottedTangent P X) (x : V) :
    ∃ s : Set V, s.Finite ∧ ∀ n : ℕ, (dottedGenerator poly h ^ n) x ∈ Submodule.span ℂ s := by
  obtain ⟨l,w,a,orb⟩ := poly x
  let U := Submodule.span ℂ (Set.range a)
  have bound (n : ℕ) (g : SL2) : A g ((dottedGenerator poly h ^ n) x) ∈ U := by
    induction n generalizing g with
    | zero =>
      rw [pow_zero,Module.End.one_apply,orb]
      exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      have key (u : ℂ) :
          U.mkQ (A g (A (P u) ((dottedGenerator poly h ^ n) x))) = 0 := by
        rw [← LinearEquiv.mul_apply,← map_mul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact ih _
      have jet := change_map (change_map (generator_change poly h
        ((dottedGenerator poly h ^ n) x)) (A g).toLinearMap) U.mkQ
      simp only [LinearEquiv.coe_coe,key] at jet
      exact (Submodule.Quotient.mk_eq_zero U).mp (change_unique jet (change_const _))
  refine ⟨Set.range a,Set.finite_range _,fun n => ?_⟩
  have hn := bound n 1
  rw [map_one] at hn
  exact hn

theorem Compose.string_weight {D G : Module.End ℂ V}
    (step : ∀ y, D (G y) = G (D y) + c • G y)
    (e : D x = m • x) (n : ℕ) : D ((G ^ n) x) = (m + (n:ℂ)*c) • (G ^ n) x := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,step,ih,map_smul,Nat.cast_succ]
    module

theorem Compose.string_ends (h : dottedTangent P X)
    (step : ∀ y, rightH poly (dottedGenerator poly h y) =
      dottedGenerator poly h (rightH poly y) + c • dottedGenerator poly h y)
    (hc : c ≠ 0) (e : rightH poly x = m • x) :
    ∃ n : ℕ, (dottedGenerator poly h ^ n) x = 0 := by
  by_contra! hn
  let v (i : ℕ) := (dottedGenerator poly h ^ i) x
  have ind : LinearIndependent ℂ v := by
    apply Module.End.eigenvectors_linearIndependent' (rightH poly) (fun i : ℕ => m+(i:ℂ)*c)
    · intro i j hij
      exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hc (add_left_cancel hij))
    exact fun i => ⟨Module.End.mem_eigenspace_iff.mpr (string_weight step e i),hn i⟩
  obtain ⟨s,hs,b⟩ := string_span poly h x
  letI : Finite s := hs
  have sub : Set.range v ≤ (Submodule.span ℂ s : Set V) := by
    rintro _ ⟨i,rfl⟩
    exact b i
  letI := LinearIndependent.finite_of_le_span_finite v ind s sub
  exact not_finite ℕ

theorem Compose.raising_ends (e : rightH poly x = m • x) :
    ∃ n : ℕ, (rightE poly ^ n) x = 0 :=
  string_ends poly curve_e_tangent (bracket_he poly) (by norm_num) e

theorem Compose.lowering_ends (e : rightH poly x = m • x) :
    ∃ n : ℕ, (rightF poly ^ n) x = 0 :=
  string_ends poly curve_f_tangent (bracket_hf poly) (by norm_num) e

#print axioms XuGap.Compose.string_span
#print axioms XuGap.Compose.string_weight
#print axioms XuGap.Compose.string_ends
#print axioms XuGap.Compose.raising_ends
#print axioms XuGap.Compose.lowering_ends
end XuGap
