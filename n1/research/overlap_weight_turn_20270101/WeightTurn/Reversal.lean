import WeightTurn.Four
import WeightTurn.Symmetries

/-! With the actual reflection signs on the test function, inversion is automatic. Even parity follows from the commutation relations of two reflections. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap

variable {tr : Trajectory} {R : Renormalization tr} {i N : ℕ}

def Reflects (R : Renormalization tr) (i N : ℕ) : Prop :=
  ∀ μ V γ, R.ren i N (lrefl μ V) γ =
    Symmetry.sign μ γ • Symmetry.refl μ (R.ren i N V γ)

theorem of_covariant (h : Covariant R) (i N : ℕ) : Reflects R i N :=
  fun μ V γ => congrArg (fun F : Fam => F i N γ) (h.refl μ V)

theorem Reflects.inverse (h : Reflects R i N) (V : Label) (γ : List (Fin 4)) :
    R.ren i N (liftAll V) γ = (-1:ℂ)^γ.length • inversion (R.ren i N V γ) := by
  rw [← four_labels,← four_raw]
  simp only [h _ _ _,map_smulₛₗ,star_sign,map_mul,smul_smul,← sign_all]
  congr 1
  ring

theorem Reflects.pair (h : Reflects R i N) (a b : Fin 4) (V : Label) (γ : List (Fin 4)) :
    R.ren i N (lrefl a (lrefl b V)) γ =
    (Symmetry.sign a γ * Symmetry.sign b γ) •
    Symmetry.refl a (Symmetry.refl b (R.ren i N V γ)) := by
  rw [h,h,map_smulₛₗ,star_sign,smul_smul]

theorem Reflects.parity (h : Reflects R i N) (V : Label) (γ : List (Fin 4)) :
    R.ren i N (lpar V) γ = par (R.ren i N V γ) := by
  have k (W : Label) : R.ren i N (lpar (lrefl 1 (lrefl 0 W))) γ =
      par (R.ren i N (lrefl 1 (lrefl 0 W)) γ) := by
    rw [← lrefl_comm (by decide : (0 : Fin 4) ≠ 1),h.pair,h.pair,
      refl_comm (by decide : (0 : Fin 4) ≠ 1),map_smul,mul_comm]
  simpa only [lrefl_lrefl] using k (lrefl 0 (lrefl 1 V))

theorem reflect_iff :
    Covariant R ↔ ∀ i N, Reflects R i N := by
  refine ⟨of_covariant,fun h => ⟨fun a V => ?_,fun V => ?_⟩⟩
  · funext i N
    ext1 γ
    exact h i N a V γ
  · funext i N
    ext1 γ
    exact (h i N).parity V γ

end WeightTurn

#print axioms WeightTurn.of_covariant
#print axioms WeightTurn.Reflects.inverse
#print axioms WeightTurn.Reflects.pair
#print axioms WeightTurn.Reflects.parity
#print axioms WeightTurn.reflect_iff
