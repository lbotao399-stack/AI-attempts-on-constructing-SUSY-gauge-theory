import SelectedSector.Interpolation
import SelectedSector.PowerError

/-! Test linear relations among the readings. The same interpolation
argument handles the power law at the separated pair and ordinary
convergence at each Laurent order. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {I D U : Type} [AddCommGroup D] [Module ℂ D]
    {r : I → D →ₗ[ℂ] ℂ} {x : U → I → ℂ} {E : Submodule ℂ (U → ℂ)}

def Consistent (r : I → D →ₗ[ℂ] ℂ) (x : U → I → ℂ) (E : Submodule ℂ (U → ℂ)) : Prop :=
  ∀ i (m : ℕ) (s : Fin m → I) (c : Fin m → ℂ), r i = ∑ j, c j • r (s j) →
    (fun t => x t i - ∑ j, c j * x t (s j)) ∈ E

theorem Consistent.fit (h : Consistent r x E) (A : Interpolation r) (i : I) :
    (fun t => x t i - r i (A.apply (x t))) ∈ E := by
  let c := fun j => r i (A.read (Pi.basisFun ℂ _ j))
  have he : r i = ∑ j, c j • r (A.pick j) := by
    ext v
    have hu := A.linear i (fun j => r j v)
    rw [A.exact] at hu
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,c,mul_comm] using hu
  simp_rw [A.linear,mul_comm (x _ _)]
  exact h i A.m A.pick c he

theorem consistent_of_fit (y : U → D) (h : ∀ i, (fun t => x t i - r i (y t)) ∈ E) :
    Consistent r x E := by
  intro i m s c e
  have hs : (∑ j, c j • (fun t => x t (s j) - r (s j) (y t))) ∈ E :=
    E.sum_mem (fun j _ => E.smul_mem (c j) (h (s j)))
  have he := E.sub_mem (h i) hs
  convert he using 1
  funext t
  simp only [e,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Pi.sub_apply,
    Finset.sum_apply,Pi.smul_apply,mul_sub,Finset.sum_sub_distrib]
  ring

def nullReadings (l : Filter U) : Submodule ℂ (U → ℂ) where
  carrier := {y | Tendsto y l (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := fun {_ _} h g => by
    simpa only [mem_setOf_eq,add_zero] using Tendsto.add h g
  smul_mem' := fun c _ h => by
    simpa only [mem_setOf_eq,smul_zero] using Tendsto.const_smul h c

def powerReadings : Submodule ℂ (ℝ → ℂ) where
  carrier := {y | PowerError y}
  zero_mem' := PowerError.zero
  add_mem' := fun {_ _} h g => PowerError.add h g
  smul_mem' c x h := PowerError.control h (norm_nonneg c) (fun t => norm_smul_le c (x t))

#print axioms XuGap.SelectedSector.Consistent
#print axioms XuGap.SelectedSector.Consistent.fit
#print axioms XuGap.SelectedSector.consistent_of_fit
#print axioms XuGap.SelectedSector.nullReadings
#print axioms XuGap.SelectedSector.powerReadings
end XuGap.SelectedSector
