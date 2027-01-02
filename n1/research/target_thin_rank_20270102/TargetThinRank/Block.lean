import TargetThinRank.Transport
import TargetThinRank.Raw

/-! A rescaled test is a finite superposition of separated measurements in the original theory. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable [FiniteDimensional ℂ E] {R J : Type} {W : Word R → ℂ}
    {T : I → Experiment R E} {ρ : ℕ → E ≃ₗ[ℂ] E}

structure Block (I : Type) where
  size : ℕ
  tag : Fin size → I
  weight : Fin size → ℂ

def reading (W : Word R → ℂ) (T : I → Experiment R E)
    (D : Block I) (U : E ≃ₗ[ℂ] E) : E →L[ℂ] ℂ :=
  (∑ j, D.weight j • response (T (D.tag j)) W).comp
    U.symm.toLinearMap.toContinuousLinearMap

theorem reading_apply (D : Block I) (U : E ≃ₗ[ℂ] E) (x : E) :
    reading W T D U x =
      ∑ j, D.weight j * connected W (row (T (D.tag j)) (U.symm x))
        (T (D.tag j)).spectator := by
  simp only [reading,ContinuousLinearMap.comp_apply,_root_.sum_apply,
    _root_.smul_apply,smul_eq_mul,response_apply]
  rfl

def ultraviolet (W : Word R → ℂ) (T : I → Experiment R E)
    (ρ : ℕ → E ≃ₗ[ℂ] E) (D : ℕ → J → Block I) (q : ℕ) (j : J) :=
  reading W T (D q j) (ρ q)

theorem zero_uv (D : ℕ → J → Block I) (q : ℕ) :
    transported ρ (common fun i => scaled W (T i)) q ≤ common (ultraviolet W T ρ D q) := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_common.mpr
  intro i
  have h := (reads_zero W T x).mp hx
  rw [ultraviolet,reading_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,connected,h,sub_self,mul_zero]

end
end TargetThinRank

#print axioms TargetThinRank.Block
#print axioms TargetThinRank.reading
#print axioms TargetThinRank.reading_apply
#print axioms TargetThinRank.ultraviolet
#print axioms TargetThinRank.zero_uv
