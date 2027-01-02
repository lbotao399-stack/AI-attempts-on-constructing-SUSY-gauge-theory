import XuGap.TwistedJacobi
import XuGap.GradedNet

/-! On the compact generators, a single chirality of the Ward
identity suffices to determine both charge parities. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H}

def Signed (Γ A : Module.End ℂ D) (p : Bool) : Prop :=
  ∀ x, Γ (A x) = if p then -A (Γ x) else A (Γ x)

theorem Signed.commute {Γ Q A : Module.End ℂ D} {p : Bool} (hA : Signed Γ A p)
    (hB : Signed Γ (gradedDiff Q A p) (!p)) : Commute (Q * Γ + Γ * Q) A := by
  apply LinearMap.ext
  intro x
  have he := hB x
  cases p
  · simp only [Signed,Bool.false_eq_true,if_false] at hA
    simp only [gradedDiff,oddDiff,Bool.false_eq_true,if_false,Bool.not_false,if_true,
      LinearMap.sub_apply,Module.End.mul_apply,map_sub,hA] at he
    rw [sub_eq_iff_eq_add] at he
    simp only [LinearMap.add_apply,Module.End.mul_apply,hA,he,map_add]
    abel
  · simp only [Signed,if_true] at hA
    simp only [gradedDiff,if_true,Bool.not_true,Bool.false_eq_true,if_false,
      LinearMap.add_apply,Module.End.mul_apply,map_add,hA] at he
    rw [←sub_eq_add_neg,sub_eq_iff_eq_add] at he
    simp only [LinearMap.add_apply,Module.End.mul_apply,hA,he,map_neg,map_add]
    abel

variable {ι : Type}

def chain (A : ι → Module.End ℂ D) (Ω : D) (l : List ι) : D :=
  l.foldr (fun i w => A i w) Ω

theorem chain_zero {A : ι → Module.End ℂ D} {Ω : D} (Q : Module.End ℂ D)
    (hΩ : Q Ω = 0) (h : ∀ i, Commute Q (A i)) (l : List ι) : Q (chain A Ω l) = 0 := by
  induction l with
  | nil => exact hΩ
  | cons i l ih =>
    change Q (A i (chain A Ω l)) = 0
    rw [show Q (A i (chain A Ω l)) = A i (Q (chain A Ω l)) from
      DFunLike.congr_fun (h i).eq _,ih,map_zero]

theorem sign_formal [CompleteSpace H] (Γ : Grading D) (x y : D) :
    ⟪Γ.core x,y⟫_ℂ = ⟪x,Γ.core y⟫_ℂ := by
  change ⟪Γ.sign x,(y:H)⟫_ℂ = ⟪(x:H),Γ.sign y⟫_ℂ
  rw [←ContinuousLinearMap.adjoint_inner_right,Γ.hermitian]

#print axioms XuGap.SelectedSector.Signed
#print axioms XuGap.SelectedSector.Signed.commute
#print axioms XuGap.SelectedSector.chain
#print axioms XuGap.SelectedSector.chain_zero
#print axioms XuGap.SelectedSector.sign_formal
end XuGap.SelectedSector
