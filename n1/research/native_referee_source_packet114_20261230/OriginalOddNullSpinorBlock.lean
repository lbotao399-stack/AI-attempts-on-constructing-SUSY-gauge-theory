import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
namespace OriginalQuarter
open Matrix
open scoped BigOperators
noncomputable section
abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev Weyl := Fin 2 → ℂ
abbrev Variables := Bool × Fin 2 × Fin 2
abbrev Group := SL2 × SL2

local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

/-- Entries in EXACT original Moves.rot_poly convention: true selects the
undotted SL2, false selects the dotted SL2. -/
def entries (g : Group) (i : Variables) : ℂ :=
  if i.1 then g.1.1 i.2.1 i.2.2 else g.2.1 i.2.1 i.2.2

/-- A standard two-dimensional block for each pair in the even-dimensional
odd null complement. This block is intentionally not a trivial action. -/
def standardLeft : Group→*Module.End ℂ Weyl where
  toFun g := Matrix.toLin' (g.1.1)
  map_one' := by
    change Matrix.toLin' ((1:SL2):Matrix (Fin 2) (Fin 2) ℂ)=1
    rw [SpecialLinearGroup.coe_one,Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    change Matrix.toLin' ((g.1*h.1:SL2):Matrix (Fin 2) (Fin 2) ℂ)=_
    rw [SpecialLinearGroup.coe_mul,Matrix.toLin'_mul]
    rfl

theorem standardLeft_central (x : Weyl) : standardLeft (-1,-1) x= -x := by
  change Matrix.toLin' ((-1:SL2):Matrix (Fin 2) (Fin 2) ℂ) x= -x
  rw [SpecialLinearGroup.coe_neg,SpecialLinearGroup.coe_one,Matrix.toLin'_apply]
  rw [Matrix.neg_mulVec,Matrix.one_mulVec]

/-- Polynomial matrix coefficients of the standard left block in the
literal A,B entry variables of the original typed condition. -/
theorem standardLeft_poly (x : Weyl) (ℓ : Weyl→ₗ[ℂ] ℂ) :
    ∃p : MvPolynomial Variables ℂ,∀g,ℓ (standardLeft g x)=MvPolynomial.eval (entries g) p := by
  refine ⟨∑i : Fin 2,∑j : Fin 2,MvPolynomial.C (x j*ℓ (Pi.single i 1))*MvPolynomial.X (true,i,j),?_⟩
  intro g
  have hdecomp (v : Weyl) : (∑i : Fin 2,v i • Pi.single i 1)=v := by
    funext i
    simp [Pi.single_apply,Pi.smul_apply]
  have hv : standardLeft g x=∑i : Fin 2,(∑j : Fin 2,g.1.1 i j*x j) • Pi.single i 1 := by
    have h := (hdecomp (standardLeft g x)).symm
    simpa [standardLeft,Matrix.toLin'_apply,Matrix.mulVec,dotProduct] using h
  rw [hv,map_sum]
  simp only [map_smul,smul_eq_mul,Finset.sum_mul,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,entries,if_true,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Even null complements use the trivial polynomial block. -/
def trivialBlock (W : Type*) [AddCommGroup W] [Module ℂ W] : Group→*Module.End ℂ W := 1

theorem trivialBlock_central (W : Type*) [AddCommGroup W] [Module ℂ W] (x : W) :
    trivialBlock W (-1,-1) x=x := rfl

theorem trivialBlock_poly (W : Type*) [AddCommGroup W] [Module ℂ W]
    (x : W) (ℓ : W→ₗ[ℂ] ℂ) : ∃p : MvPolynomial Variables ℂ,
    ∀g,ℓ (trivialBlock W g x)=MvPolynomial.eval (entries g) p := by
  exact ⟨MvPolynomial.C (ℓ x),fun g=>by simp [trivialBlock]⟩

#print axioms standardLeft_central
#print axioms standardLeft_poly
#print axioms trivialBlock_central
#print axioms trivialBlock_poly
end
end OriginalQuarter
