import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeLocalPresumPrincipalCovariance432
    (C:Matrix I I ℝ)(hC:C.PosDef)(K:ℝ)(hK:0<K)
    (hUpper:(K•(1:Matrix I I ℝ)-C).PosSemidef)
    (S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re):
    let D:=C.submatrix (fun i:S=>i.val) (fun i:S=>i.val)
    let Q:=y⁻¹•D⁻¹
    let C0:=(y/β.re)•D
    let Kc:=(y/β.re)*K
    D.PosDef ∧ Q.PosDef ∧ (0<Kc) ∧ (β.re•Q)*C0=1 ∧
      (Kc•(1:Matrix S S ℝ)-C0).PosSemidef:=by
  intro D Q C0 Kc
  let e:S↪I:=⟨Subtype.val,Subtype.val_injective⟩
  have hD:D.PosDef:=hC.submatrix e.injective
  have hs:0<y/β.re:=div_pos hy hβ
  have hQ:Q.PosDef:=hD.inv.smul (inv_pos.2 hy)
  refine ⟨hD,hQ,mul_pos hs hK,?_,?_⟩
  · change (β.re•(y⁻¹•D⁻¹))*((y/β.re)•D)=1
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,smul_smul,smul_smul,
      Matrix.nonsing_inv_mul D hD.det_pos.ne'.isUnit]
    rw [show (y/β.re)*β.re*y⁻¹=1 by field_simp,one_smul]
  · have hd:(K•(1:Matrix S S ℝ)-D).PosSemidef:=by
      have hh:=hUpper.submatrix (fun i:S=>i.val)
      have he:(K•(1:Matrix I I ℝ)-C).submatrix (fun i:S=>i.val) (fun i:S=>i.val)=K•(1:Matrix S S ℝ)-D:=by
        ext i j
        by_cases hij:i=j
        · subst j; simp [D,Matrix.submatrix,Matrix.one_apply]
        · simp [D,Matrix.submatrix,Matrix.one_apply,hij]
      rw [he] at hh
      exact hh
    change (((y/β.re)*K)•(1:Matrix S S ℝ)-(y/β.re)•D).PosSemidef
    rw [←smul_smul,←smul_sub]
    exact hd.smul hs.le
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalPresumPrincipalCovariance432
