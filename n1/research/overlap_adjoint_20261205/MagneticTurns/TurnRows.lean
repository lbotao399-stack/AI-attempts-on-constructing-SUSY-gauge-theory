import TurnSite

/-!
# Adjoint action on site blocks and triplets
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
variable {ι : Type}

def siteFrame (g : Site n → SU2) : Op n := fun i j =>
  if i.1 = j.1 ∧ i.2.1 = j.2.1 then adMatrix (g i.1) i.2.2 j.2.2 else 0

def triplet (x : Site n) (j : Fin 4) (A : Matrix (Slot n) ι ℂ) : Matrix (Fin 3) ι ℂ :=
  fun k => A (x,j,k)

theorem siteFrame.left (g : Site n → SU2) (A : Matrix (Slot n) ι ℂ)
    (x : Site n) (j : Fin 4) (k : Fin 3) (l : ι) :
    (siteFrame g * A) (x,j,k) l = ∑ i, adMatrix (g x) k i * A (x,j,i) l := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single x]
  · rw [Fintype.sum_prod_type,sum_eq_single j]
    · simp [siteFrame]
    · intro i _ h; simp [siteFrame,Ne.symm h]
    simp
  · intro i _ h; simp [siteFrame,Ne.symm h]
  simp

theorem siteFrame.right (g : Site n → SU2) (A : Matrix ι (Slot n) ℂ)
    (l : ι) (x : Site n) (j : Fin 4) (k : Fin 3) :
    (A * siteFrame g) l (x,j,k) = ∑ i, A l (x,j,i) * adMatrix (g x) i k := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single x]
  · rw [Fintype.sum_prod_type,sum_eq_single j]
    · simp [siteFrame]
    · intro i _ h; simp [siteFrame,h]
    simp
  · intro i _ h; simp [siteFrame,h]
  simp

theorem siteFrame.conj_eq (g : Site n → SU2) : (siteFrame g)ᴴ = siteFrame g⁻¹ := by
  ext ⟨x,j,k⟩ ⟨y,i,l⟩
  simp only [Matrix.conjTranspose_apply,siteFrame,Pi.inv_apply,adjoint_inverse,Matrix.star_apply]
  by_cases h : x = y
  · subst y; by_cases e : j = i <;> simp [e,eq_comm]
  simp [h,Ne.symm h]

theorem siteFrame.mul (g h : Site n → SU2) : siteFrame g * siteFrame h = siteFrame (g*h) := by
  ext ⟨x,j,k⟩ ⟨y,i,l⟩
  rw [siteFrame.left]
  by_cases s : x=y ∧ j=i
  · obtain ⟨rfl,rfl⟩ := s
    simp [siteFrame,adjoint_mul,Matrix.mul_apply]
  simp [siteFrame,s]

theorem siteFrame.unit (n : ℕ) : siteFrame (1 : Site n → SU2) = 1 := by
  ext ⟨x,j,k⟩ ⟨y,i,l⟩
  simp [siteFrame,adjoint_one,Matrix.one_apply,and_assoc,ite_and]

theorem siteFrame.gram (g : Site n → SU2) : (siteFrame g)ᴴ * siteFrame g = 1 := by
  rw [conj_eq,mul,inv_mul_cancel,unit]

theorem triplet.turn (g : Site n → SU2) (x : Site n) (j : Fin 4) (A : Matrix (Slot n) ι ℂ) :
    triplet x j (siteFrame g * A) = adMatrix (g x) * triplet x j A := by
  ext k l
  exact siteFrame.left _ _ _ _ _ _

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.siteFrame.left
#print axioms XuGap.MagneticGrid.Centered.siteFrame.right
#print axioms XuGap.MagneticGrid.Centered.siteFrame.conj_eq
#print axioms XuGap.MagneticGrid.Centered.siteFrame.mul
#print axioms XuGap.MagneticGrid.Centered.siteFrame.unit
#print axioms XuGap.MagneticGrid.Centered.siteFrame.gram
#print axioms XuGap.MagneticGrid.Centered.triplet.turn

/-!
# Gauge covariance of the actual shifted tiles and their mean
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
variable [NeZero n] {x : Site n} {v : SU2}
variable [NeZero m]
def coarseSites (g : Site (n*m) → SU2) : Site n → SU2 :=
  fun x => g (baseSite m x)

theorem shifted_move (g : Site (n*m) → SU2) (z : ℝ) (U : Config (n*m)) (q : Placement m) :
    shiftedRows n m z (moveLinks g U) q =
      siteFrame (coarseSites g) * shiftedRows n m z U q * siteFrame g⁻¹ := by
  ext ⟨x,i,b⟩ ⟨y,j,k⟩
  obtain ⟨⟨p,r⟩,rfl⟩ := (placed n m q).surjective y
  rw [←placed_end,siteFrame.right,shifted_entry]
  simp only [siteFrame.left,shifted_entry,moveLinks.path,adjoint_mul,coarseSites,Pi.inv_apply]
  by_cases e : x=p ∧ i=j
  · obtain ⟨rfl,rfl⟩ := e
    simp only [and_self,if_true,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp [e]

theorem smooth_move (g : Site (n*m) → SU2) (z : ℝ) (U : Config (n*m)) :
    smoothRows n m z (moveLinks g U) =
      siteFrame (coarseSites g) * smoothRows n m z U * siteFrame g⁻¹ := by
  rw [smoothRows,smoothRows,←meanRows.left,←meanRows.right]
  exact congrArg meanRows (funext (shifted_move g z U))

omit [NeZero n] [NeZero m] in
theorem residual_move (g : Site n → SU2) (h : Site m → SU2) (A : Matrix (Slot m) (Slot n) ℂ)
    (r : ℝ) :
    rowResidual r (siteFrame h * A * siteFrame g⁻¹) (siteFrame h * A * siteFrame g⁻¹) =
      siteFrame g * rowResidual r A A * siteFrame g⁻¹ := by
  simp only [rowResidual,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,conjTranspose_mul,siteFrame.conj_eq,inv_inv]
  rw [siteFrame.mul,mul_inv_cancel,siteFrame.unit]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (siteFrame h⁻¹) (siteFrame h),siteFrame.mul,inv_mul_cancel,
    siteFrame.unit,Matrix.one_mul]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.shifted_move
#print axioms XuGap.MagneticGrid.Centered.smooth_move
#print axioms XuGap.MagneticGrid.Centered.residual_move
