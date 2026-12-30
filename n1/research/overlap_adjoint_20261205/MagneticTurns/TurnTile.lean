import TurnRows
import TurnSquare

/-!
# The exact spin and color diagonal of a shifted tile
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 Link fundamental traceReal gaugeHaar
  coord advance adjColor colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul adjoint_inverse
  adjoint_unitaryL adjoint_unitaryR)
variable {c s r y : ℝ}
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_inv fundamental_trace_le fundamental_add_star)
open XuGap.ActualU1AdjointAlgebraU01 (colorBasis_skew colorBasis_trace colorCoeff
  adjColor_eq_colorCoeff colorCoeff_add colorCoeff_smul colorCoeff_basis)
def colorDiagonal (A : Op n) (d : ℝ) :=
  ∀ (x : Site n) (j i : Fin 4) (b k : Fin 3),
    A (x,j,b) (x,i,k) = (d:ℂ) * (1 : Op n) (x,j,b) (x,i,k)

theorem tile_diagonal (E : Site n × Site m ≃ Site (n*m)) (P : Site n → Site m → SU2) (w : ℝ) :
    colorDiagonal ((tiles E P w)ᴴ * tiles E P w) (w^2) := by
  intro x j i b k
  obtain ⟨⟨t,l⟩,rfl⟩ := E.surjective x
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single t]
  · rw [Fintype.sum_prod_type,sum_eq_single j]
    · have h : ((adMatrix (P t l))ᴴ * adMatrix (P t l)) b k = (1 : XuGap.ActualU1AdjointAlgebraU01.Mat3) b k := by
        rw [show (adMatrix (P t l))ᴴ * adMatrix (P t l) = 1 from adjoint_unitaryL _]
      rw [Matrix.mul_apply] at h
      by_cases e : i = j
      · subst i
        simp only [Matrix.conjTranspose_apply,tiles_at,and_self,if_true,star_mul',
          Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
        calc
          _ = (w:ℂ)^2 * ((1 : XuGap.ActualU1AdjointAlgebraU01.Mat3) b k) := by
            rw [←h,Finset.mul_sum]
            exact sum_congr rfl fun _ _ => by simp only [conjTranspose_apply,Complex.star_def]; ring
          _ = _ := by simp [Matrix.one_apply]
      simp [conjTranspose_apply,tiles_at,Ne.symm e,Matrix.one_apply]
    · intro i _ h; simp [conjTranspose_apply,tiles_at,h]
    simp
  · intro y _ h; simp [conjTranspose_apply,tiles_at,h]
  simp

def tileShare (m : ℕ) := 1 - ((m:ℝ)^4)⁻¹

theorem shifted_diagonal [NeZero n] [NeZero m] (z : ℝ) (U : Config (n*m)) (q : Placement m) :
    let P := shiftedRows n m z U q
    let r := Real.exp z / m
    colorDiagonal (rowResidual r P P) (r * tileShare m) := by
  intro P r x j i b k
  have h : colorDiagonal (Pᴴ * P) ((Real.exp (z/2) * weight m)^2) := tile_diagonal _ _ _
  have u : (Real.exp (z/2) * weight m)^2 = r * ((m:ℝ)^4)⁻¹ := by
    rw [mul_pow,sq (Real.exp _),←Real.exp_add,add_halves]
    apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℝ) ≠ 0))).mpr
    rw [mul_assoc,mul_comm (weight m^2),weight_sq]
    exact (div_eq_mul_inv _ _).symm
  rw [rowResidual,sub_apply,Matrix.smul_apply,h,u,tileShare]
  simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.tile_diagonal
#print axioms XuGap.MagneticGrid.Centered.shifted_diagonal

/-!
# Exactly one local increment per residual triplet
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 Link fundamental traceReal gaugeHaar
  coord advance adjColor colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul adjoint_inverse
  adjoint_unitaryL adjoint_unitaryR)
variable {c s r y : ℝ}
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_inv fundamental_trace_le fundamental_add_star)
open XuGap.ActualU1AdjointAlgebraU01 (colorBasis_skew colorBasis_trace colorCoeff
  adjColor_eq_colorCoeff colorCoeff_add colorCoeff_smul colorCoeff_basis)
open XuGap.ActualU1AdjointAlgebraU01 (Mat3)

theorem triplet.right_turn {d : ℝ} {E : Op n} (h : colorDiagonal E d)
    (x : Site n) (j : Fin 4) (v : SU2) :
    triplet x j (E * siteFrame (atSite x v)⁻¹) =
      triplet x j E + turnDiff d (triplet x j 1) v⁻¹ := by
  unfold colorDiagonal at h
  ext b ⟨y,i,k⟩
  rw [Matrix.add_apply,turnDiff,Matrix.smul_apply,Matrix.mul_apply]
  simp only [triplet,siteFrame.right,Pi.inv_apply,atSite,Matrix.one_apply,Prod.mk.injEq]
  by_cases p : y = x
  · subst y
    by_cases t : j=i
    · subst i
      simp [h,Matrix.one_apply,colorDelta,ite_mul,mul_ite,Finset.sum_ite_eq]
      split_ifs <;> ring
    simp [h,Matrix.one_apply,t]
  simp [p,Ne.symm p,adjoint_one,Matrix.one_apply,mul_ite]

theorem triplet.move {d : ℝ} {E : Op n} (h : colorDiagonal E d)
    (x : Site n) (j : Fin 4) (v : SU2) :
    let g := atSite x v
    triplet x j (siteFrame g * E * siteFrame g⁻¹) =
      adMatrix v * (triplet x j E + turnDiff d (triplet x j 1) v⁻¹) := by
  dsimp only
  rw [Matrix.mul_assoc,triplet.turn,triplet.right_turn h,show atSite x v x = v by simp [atSite]]

theorem triplet.placement [NeZero n] [NeZero m] (z : ℝ) (U : Config (n*m))
    (q : Placement m) (x : Site (n*m)) (j : Fin 4) (v : SU2) :
    let r := Real.exp z / m
    let E := fun A => rowResidual r (shiftedRows n m z A q) (shiftedRows n m z A q)
    triplet x j (E (spinSite x v U)) =
      adMatrix v * (triplet x j (E U) + turnDiff (r*tileShare m) (triplet x j 1) v⁻¹) := by
  dsimp only
  rw [spinSite,shifted_move,residual_move]
  exact triplet.move (shifted_diagonal z U q) _ _ _

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.triplet.right_turn
#print axioms XuGap.MagneticGrid.Centered.triplet.move
#print axioms XuGap.MagneticGrid.Centered.triplet.placement
