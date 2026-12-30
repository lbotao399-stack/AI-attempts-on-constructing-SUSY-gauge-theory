import PuBase

/-!
# Extracting the real coefficient from a scalar density
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

variable {F : localPoly T →ₗ[ℂ] ℂ} {c : ℝ}

theorem unit_value (h : Domination T F c) (n : ‖(T.Ω : T.H)‖ = 1) :
    (F (ident T)).im = 0 ∧ 0 ≤ (F (ident T)).re ∧ (F (ident T)).re ≤ c := by
  have k := h (ident T) (ident T) (fun _ _ => rfl) (ident T) (one_mul _).symm
  change _ ∧ _ ∧ _ ≤ c * ‖(T.Ω : T.H)‖ ^ 2 at k
  simpa only [n,one_pow,mul_one] using k

theorem scalar_parts (s : Seed T) (n : ‖(T.Ω : T.H)‖ = 1)
    (q : Scalar T) : Parts T := by
  intro F c hc h
  obtain ⟨B,⟨p,_,w⟩,_⟩ := (representation s F c hc).mp h
  obtain ⟨z,rfl⟩ := q B p
  have t (A : localPoly T) : F A = z * omega T A := by
    rw [w,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right]
    rfl
  have e : F (ident T) = z := by rw [t,omega_one n (I := ident T) rfl,mul_one]
  obtain ⟨r,u,v⟩ := unit_value h n
  rw [e] at r u v
  refine ⟨z.re,u,v,?_⟩
  intro A
  have f : (z.re : ℂ) = z := Complex.ext rfl r.symm
  rw [f]
  exact t A

#print axioms SectorPurity.unit_value
#print axioms SectorPurity.scalar_parts
end SectorPurity
