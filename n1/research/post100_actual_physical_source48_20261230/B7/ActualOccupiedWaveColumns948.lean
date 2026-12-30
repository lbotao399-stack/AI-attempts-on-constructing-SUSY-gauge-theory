import Mathlib.Data.Matrix.Block
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Abel
/-! Rectangular (1), actual wave both columns on the same target.
The supplied fixed row is not conjugated by the complex wave. -/
noncomputable section
open Matrix
open scoped Matrix
namespace LatticeGap.ActualOccupiedWaveColumns948
variable {Fp Fm Gp Gm : Type*}
  [Fintype Fp] [DecidableEq Fp] [Fintype Fm] [DecidableEq Fm]
  [Fintype Gp] [DecidableEq Gp] [Fintype Gm] [DecidableEq Gm]

def fine0 (S : Matrix Gm Fm ℂ) : Matrix (Fp ⊕ Gm) (Fp ⊕ Fm) ℂ :=
  fromBlocks 1 0 0 S
def fine1 (S : Matrix Gm Fm ℂ) : Matrix (Fp ⊕ Gm) (Fp ⊕ Fm) ℂ :=
  fromBlocks 0 0 0 S
def coarse0 (Sd : Matrix Fp Gp ℂ) : Matrix (Fp ⊕ Gm) (Gp ⊕ Gm) ℂ :=
  fromBlocks Sd 0 0 1
def coarse1 (Sd : Matrix Fp Gp ℂ) : Matrix (Fp ⊕ Gm) (Gp ⊕ Gm) ℂ :=
  fromBlocks Sd 0 0 0

omit [Fintype Fp] [Fintype Fm] [DecidableEq Fm] [Fintype Gm] [DecidableEq Gm] in
theorem fine_wave (η : ℂ) (S : Matrix Gm Fm ℂ) :
    fine0 (Fp:=Fp) ((1+η) • S) = fine0 S + η • fine1 S := by
  ext i j
  cases i <;> cases j <;>
    simp [fine0,fine1,Matrix.smul_apply,smul_eq_mul,add_mul]

omit [Fintype Fp] [DecidableEq Fp] [Fintype Gp] [DecidableEq Gp] [Fintype Gm] in
theorem coarse_wave (η : ℂ) (Sd : Matrix Fp Gp ℂ) :
    coarse0 (Gm:=Gm) ((1+η) • Sd) = coarse0 Sd + η • coarse1 Sd := by
  ext i j
  cases i <;> cases j <;>
    simp [coarse0,coarse1,Matrix.smul_apply,smul_eq_mul,add_mul]

section Target
variable {X D V W : Type*} [Fintype X] [DecidableEq X] [Fintype D]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [Fintype D] in
/-- Relative column identity before either output graph or Wick evaluation. -/
theorem relativeColumn (η : ℂ) (C R : Matrix X X ℂ)
    (L L1 : Matrix X D ℂ) (hR : R*(1+η • C)=1) :
    R*(L+η • L1)=L+η • (R*(L1-C*L)) := by
  have h := congrArg (fun Z : Matrix X X ℂ => Z*L) hR
  simp only [Matrix.add_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.mul_assoc] at h
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,smul_sub]
  rw [Matrix.mul_add,Matrix.mul_smul] at h
  have hh : R*L=L-η • (R*(C*L)) := eq_sub_of_add_eq h
  rw [hh]
  abel

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- Any retained fixed row, including a compressed inverse component,
uses the same relative column without conjugating η. -/
theorem relativeRow (η : ℂ) (C R : Matrix X X ℂ)
    (L L1 : Matrix X D ℂ) (J : Matrix V X ℂ) (hR : R*(1+η • C)=1) :
    (J*R)*(L+η • L1)-J*L = η • (J*(R*(L1-C*L))) := by
  rw [Matrix.mul_assoc,relativeColumn η C R L L1 hR,Matrix.mul_add,Matrix.mul_smul]
  abel

omit [DecidableEq W] in
theorem relativeGraph (η : ℂ) (C R : Matrix X X ℂ)
    (G G1 : Matrix X W ℂ) (T : Matrix W X ℂ) (H : Matrix W W ℂ)
    (hR : R*(1+η • C)=1) :
    -(((T*R)*(G+η • G1))*H) - (-(T*G*H)) =
      -(η • ((T*(R*(G1-C*G)))*H)) := by
  rw [Matrix.mul_assoc T R,relativeColumn η C R G G1 hR,
    Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul]
  abel

omit [DecidableEq V] in
theorem relativeWick (η : ℂ) (C R : Matrix X X ℂ)
    (F F1 : Matrix X V ℂ) (B : Matrix V V ℂ) (K : Matrix V X ℂ)
    (hR : R*(1+η • C)=1) :
    B*((K*R)*(F+η • F1))-B*(K*F) =
      η • (B*(K*(R*(F1-C*F)))) := by
  rw [Matrix.mul_assoc K R,relativeColumn η C R F F1 hR,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul]
  abel

omit [DecidableEq V] [DecidableEq W] in
theorem relativeHole (η : ℂ) (C R : Matrix X X ℂ)
    (G G1 : Matrix X W ℂ) (B : Matrix V V ℂ) (K : Matrix V X ℂ)
    (H : Matrix W W ℂ) (hR : R*(1+η • C)=1) :
    B*((K*R)*(G+η • G1))*H - B*(K*G)*H =
      η • (B*(K*(R*(G1-C*G)))*H) := by
  rw [Matrix.mul_assoc K R,relativeColumn η C R G G1 hR,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.add_mul,Matrix.smul_mul]
  abel

end Target
#print axioms fine_wave
#print axioms coarse_wave
#print axioms relativeColumn
#print axioms relativeRow
#print axioms relativeGraph
#print axioms relativeWick
#print axioms relativeHole
end LatticeGap.ActualOccupiedWaveColumns948
end
