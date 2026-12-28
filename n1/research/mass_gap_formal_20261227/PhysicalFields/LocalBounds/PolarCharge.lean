import LocalBounds.WordBracket

/-!
Complex chiral charges are recovered by polarizing two real charges
of the original theory. The conjugated coefficients on the undotted
side are fixed by the same spin frame as the cut algebra.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

open Continuum (Point)
variable {z : Z} {W : ℕ → Ops D} {M : ℝ} {N : ℕ}

open Continuum (Grading)


theorem Compose.chiral_parts (q : Charges g φ) (z : Z) :
    q.realOp (conj z.1) (conj z.2) = rayOp q z + (rayOp q z).dagger ∧
    q.realOp (Complex.I*conj z.1) (Complex.I*conj z.2) =
      Complex.I • rayOp q z + (-Complex.I) • (rayOp q z).dagger := by
  constructor
  · apply Subtype.ext
    change D3.realCharge q.physical _ _ =
      undottedCharge q.physical z + (rayOp q z).dagger.act
    rw [ray_dagger]
    simp only [D3.realCharge,undottedCharge,spinCharge,starRingEnd_self_apply]
  · apply Subtype.ext
    change D3.realCharge q.physical _ _ =
      Complex.I • undottedCharge q.physical z + (-Complex.I) • (rayOp q z).dagger.act
    rw [ray_dagger]
    simp only [D3.realCharge,undottedCharge,spinCharge,smul_add,smul_smul,
      map_mul,Complex.conj_I,starRingEnd_self_apply]

theorem Compose.charge_polarization (q : Charges g φ) (z : Z) :
    let R := q.realOp (conj z.1) (conj z.2)
    let T := q.realOp (Complex.I * conj z.1) (Complex.I * conj z.2)
    rayOp q z = (1/2:ℂ) • R + (-Complex.I/2) • T ∧
    (rayOp q z).dagger = (1/2:ℂ) • R + (Complex.I/2) • T := by
  dsimp only
  rw [(chiral_parts q z).1,(chiral_parts q z).2]
  have h (A B : Ops D) (c : ℂ) :
      (1/2:ℂ) • (A+B) + c • (Complex.I • A + (-Complex.I) • B) =
        (1/2+c*Complex.I) • A + (1/2+c*(-Complex.I)) • B := by
    rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul]
  rw [h,h]
  norm_num [div_mul_eq_mul_div,Complex.I_mul_I]

#print axioms XuGap.Compose.chiral_parts
#print axioms XuGap.Compose.charge_polarization
end XuGap
