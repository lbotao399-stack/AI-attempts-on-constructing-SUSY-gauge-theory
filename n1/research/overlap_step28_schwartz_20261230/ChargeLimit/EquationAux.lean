import ChargeLimit.EquationErase
import ChargeLimit.WardProfile

/-! The auxiliary Ward identity with both coefficients free, on the original
finite signed functional. No separation in the profile identity. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open LatticeWard (Readable pair expect_scale expect_sum expect_sub readable readable_sum)
variable {β : ℝ} {c : SU2 → ℝ} {O A B R S : Mark N}

open ChargeLimit.Finite
variable {k : ℕ} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open LatticeWard (Current Admissible divergence flux defect)
variable {J : Current N}

def mix (u v : ℂ) (A B : Mark N) : Mark N := fun U => u • A U + v • B U

def variation (u v : ℂ) (β : ℝ) (x : Lattice N) (α : Fin 4) (O : Mark N) :=
  mix u v (linkVar x α O) (spinVar β x α O)

def response (u v : ℂ) (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4) :=
  mix u v (linkRow β hc x α) (spinRow β x α)

def breaking (u v : ℂ) (β : ℝ) (hc : IsCutoff c) (J : Current N) (x : Lattice N) (α : Fin 4) :
    Mark N := fun U => response u v β hc x α U - (β/4:ℂ) • divergence J x α U

def sample (u v : ℂ) (β : ℝ) (hc : IsCutoff c) (J : Current N) (α : Fin 4)
    (O : Mark N) (f : Lattice N → ℂ) :=
  ∑ x, f x * pair β c O (breaking u v β hc J x α)

theorem rule (h : Smooth O) (u v : ℂ) (β : ℝ) (hc : IsCutoff c)
    (x : Lattice N) (α : Fin 4) :
    Rule β c O (variation u v β x α O) (response u v β hc x α) :=
  ((link_rule β hc h x α).scale u).add ((shift_rule β hc h x α).scale v)

theorem balance (h : Smooth O) (hj : Admissible J) (u v : ℂ) (β : ℝ)
    (hc : IsCutoff c) (x : Lattice N) (α : Fin 4) :
    Readable β c (fun U => O U * breaking u v β hc J x α U) ∧
    expectation β c (variation u v β x α O) =
      (β/4:ℂ) * (∑ μ, (pair β c O (J x μ α) - pair β c O (J (x-unitStep μ) μ α))) +
        pair β c O (breaking u v β hc J x α) := by
  obtain ⟨_,hr,he⟩ := rule h u v β hc x α
  obtain ⟨hd,hk⟩ := LatticeWard.current_term h hj β hc x α
  have k : (fun U => O U * breaking u v β hc J x α U) =
      fun U => O U * response u v β hc x α U - (β/4:ℂ) • (O U * divergence J x α U) := by
    funext U
    rw [breaking,mul_sub,mul_smul_comm]
  rw [k,he,← hk,pair,pair,pair,k,expect_sub hr (hd.scale _),expect_scale]
  exact ⟨hr.sub (hd.scale _),by abel⟩

theorem profile (h : Smooth O) (hj : Admissible J) (u v : ℂ) (β : ℝ)
    (hc : IsCutoff c) (α : Fin 4) (f : Lattice N → ℂ) :
    (∑ x, f x * expectation β c (variation u v β x α O)) =
      (β/4:ℂ) * flux β c α J O f + sample u v β hc J α O f := by
  have e (x) := (balance h hj u v β hc x α).2
  simp only [e,mul_add,Finset.sum_add_distrib,sample]
  apply congrArg (· + _)
  rw [flux,← LatticeWard.difference f (fun p μ => pair β c O (J p μ α)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end ChargeLimit.Equation
