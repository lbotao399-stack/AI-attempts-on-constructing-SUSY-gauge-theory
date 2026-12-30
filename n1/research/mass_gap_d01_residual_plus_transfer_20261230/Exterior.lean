import MassLift.Averaging
import LatticeDag.Exchange

/-! One exterior algebra for a constant spin and color array. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped ContDiff
open LatticeGap LatticeDag
open XuGap.ActualFiniteSU2OverlapU01
def slotCode : Fin 4 × Fin 3 ≃ Fin 12 := finProdFinEquiv

/-- A single constant free field with twelve independent generators. -/
def frozen : Smooth where
  A _ _ _ := 0
  A_smooth _ := contDiff_const
  size := 12
  ψ k α _ a := (Pi.single (slotCode (α, a)) (1 : ℂ) : Fin 12 → ℂ) k
  ψ_smooth _ _ := contDiff_const

theorem frozen_free : frozen.Free where
  radial x a := by simp [frozen]
  maxwell ν x := by simp [frozen, partialD]
  dirac k α x := by simp [frozen, partialD]

theorem frozen_spin (α : Fin 4) (a : Fin 3) :
    frozen.value (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)) =
      ExteriorAlgebra.ι ℂ (Pi.single (slotCode (α, a)) (1 : ℂ) : Fin 12 → ℂ) := by
  simp only [Smooth.value, FreeAlgebra.lift_ι_apply]
  rfl

/-- This is the null space tested with arbitrary prefixes, suffixes
and matrices. It is independent of a particular action or mass. -/
def invisible (n : ℕ) [NeZero n] : Ideal (Obs n) where
  carrier := Exchange.null n
  zero_mem' := zero_mem _
  add_mem' := fun ha hb => add_mem ha hb
  smul_mem' a _ h := Exchange.null_mul_left h a

theorem two_sided (n : ℕ) [NeZero n] : (invisible n).IsTwoSided :=
  ⟨fun b h => Exchange.null_mul_right h b⟩

attribute [local instance] two_sided

variable {n : ℕ} [NeZero n]

def project (n : ℕ) [NeZero n] : Obs n →ₐ[ℂ] (Obs n ⧸ invisible n) :=
  Ideal.Quotient.mkₐ ℂ _

theorem project_zero {x : Obs n} : project n x = 0 ↔ x ∈ Exchange.null n :=
  Ideal.Quotient.eq_zero_iff_mem (I := invisible n)

theorem odd_square {x : Obs n} (hx : x ∈ Exchange.Par n 1) :
    project n x * project n x = 0 := by
  have h := Exchange.odd_comm hx hx
  rw [neg_one_smul, sub_neg_eq_add, ← two_smul ℂ] at h
  have hh := (project_zero.2 h)
  rw [map_smul, map_mul] at hh
  exact (smul_eq_zero.1 hh).resolve_left (by norm_num)


theorem odd_letter (α : Fin 4) (b : Fin 3) :
    FreeAlgebra.ι ℂ (Letter.gluino [] α, b) ∈ Exchange.RawPar 1 :=
  Submodule.subset_span ⟨[(Letter.gluino [] α, b)], by simp [Exchange.isGluino],
    by simp [LatticeGap.word]⟩

/-- Both the ordinary and the magnetic-cover polynomial maps take the
undifferentiated spin components to odd elements. -/
def OddValues (Φ : Raw →ₐ[ℂ] Obs n) : Prop :=
  ∀ α b, Φ (FreeAlgebra.ι ℂ (Letter.gluino [] α, b)) ∈ Exchange.Par n 1

def spinAt (Φ : Raw →ₐ[ℂ] Obs n) (j : Fin 12) : Obs n :=
  Φ (FreeAlgebra.ι ℂ (Letter.gluino [] (slotCode.symm j).1, (slotCode.symm j).2))

def linearSpin (Φ : Raw →ₐ[ℂ] Obs n) :
    (Fin 12 → ℂ) →ₗ[ℂ] (Obs n ⧸ invisible n) :=
  (project n).toLinearMap.comp (Fintype.linearCombination ℂ (spinAt Φ))

theorem linear_square {Φ : Raw →ₐ[ℂ] Obs n} (hΦ : OddValues Φ) (f : Fin 12 → ℂ) :
    linearSpin Φ f * linearSpin Φ f = 0 := by
  apply odd_square (x := Fintype.linearCombination ℂ (spinAt Φ) f)
  rw [Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hΦ _ _)

def evaluateAt (Φ : Raw →ₐ[ℂ] Obs n) (hΦ : OddValues Φ) :
    Smooth.Grassmann 12 →ₐ[ℂ] (Obs n ⧸ invisible n) :=
  ExteriorAlgebra.lift ℂ ⟨linearSpin Φ, linear_square hΦ⟩

theorem evaluate_spin (Φ : Raw →ₐ[ℂ] Obs n) (hΦ : OddValues Φ) (α : Fin 4) (b : Fin 3) :
    evaluateAt Φ hΦ (frozen.value (FreeAlgebra.ι ℂ (Letter.gluino [] α, b))) =
      project n (Φ (FreeAlgebra.ι ℂ (Letter.gluino [] α, b))) := by
  rw [frozen_spin, evaluateAt, ExteriorAlgebra.lift_ι_apply, linearSpin,
    LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul]
  simp only [AlgHom.toLinearMap_apply, spinAt, Equiv.symm_apply_apply]

#print axioms MassLift.slotCode
#print axioms MassLift.frozen
#print axioms MassLift.frozen_free
#print axioms MassLift.frozen_spin
#print axioms MassLift.invisible
#print axioms MassLift.two_sided
#print axioms MassLift.project
#print axioms MassLift.project_zero
#print axioms MassLift.odd_square
#print axioms MassLift.odd_letter
#print axioms MassLift.OddValues
#print axioms MassLift.spinAt
#print axioms MassLift.linearSpin
#print axioms MassLift.linear_square
#print axioms MassLift.evaluateAt
#print axioms MassLift.evaluate_spin

end MassLift
end
