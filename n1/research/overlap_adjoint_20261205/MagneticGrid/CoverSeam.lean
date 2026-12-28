import PhysicalMatrix
import XuGap.NativePActualLift947

/-!
# Fundamental covering links and the adjoint P seam

The integration coordinates are the original links of one period.
Only a forward spinor reading absorbs the constant twist at its
input. Applying an untwisted gauge action to these absorbed links
would miss a central multiplier at the double crossing.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental plaquette)
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.NativePActualLift947
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_mul)
variable {n : ℕ}

def special (u : U) (h : SU u) : SU2 :=
  ⟨⟨(u:Mat), Matrix.mem_unitaryGroup_iff'.mpr h.1⟩,h.2⟩

def unitaryLink (u : SU2) : U :=
  ⟨fundamental u,star (fundamental u),u.val.property.2,u.val.property.1⟩

theorem special_unit (u : U) (h : SU u) : unitaryLink (special u h) = u := Units.ext rfl

theorem unitary_product (u v : SU2) : unitaryLink (u*v) = unitaryLink u * unitaryLink v :=
  Units.ext rfl

def wind (x : Site n) (i : Fin 4) : Shift :=
  if (coord x i).val + 1 = n then Pi.single i 1 else 0

def seam (A : Config n) : Config n := fun p =>
  A p * special (gamma (wind p.1 p.2)) (gamma_SU _)

theorem seam_matrix (A : Config n) (x : Site n) (i : Fin 4) :
    unitaryLink (seam A (x,i)) = unitaryLink (A (x,i)) * gamma (wind x i) := by
  rw [seam,unitary_product,special_unit]

theorem seam_spin (A : Config n) (x : Site n) (i : Fin 4) (v : Fiber) :
    linkRead (seam A (x,i)) v =
      linkRead (A (x,i)) (linkRead (special (gamma (wind x i)) (gamma_SU _)) v) := by
  apply PiLp.ext
  intro l
  apply PiLp.ext
  intro j
  change (XuGap.ActualU1AdjointAlgebraU01.adMatrix (A (x,i) * _) *ᵥ (fun k => v k j)) l = _
  rw [adjoint_mul,← mulVec_mulVec]
  rfl

def crossing (k l : Shift) : U := centralMinus ^ (k 0*l 1-l 0*k 1)

theorem crossing_center (k l : Shift) (u : U) : crossing k l*u = u*crossing k l :=
  ((show Commute centralMinus u from centralMinus_central u).zpow_left _).eq

theorem crossing_order (k l : Shift) :
    gamma k * gamma l = crossing k l * (gamma l * gamma k) := by
  rw [gamma_cocycle,gamma_cocycle l,add_comm l k,crossing,_root_.zpow_sub]
  group

theorem crossing_inverse (k l : Shift) :
    gamma l * (gamma k)⁻¹ = crossing k l * ((gamma k)⁻¹ * gamma l) := by
  calc
    _ = (gamma k)⁻¹ * (gamma k * gamma l) * (gamma k)⁻¹ := by group
    _ = _ := by rw [crossing_order k l,← mul_assoc,← crossing_center]; group

theorem twisted_square (a b c d : U) (k l : Shift) :
    (a*gamma k)*(b*gamma l)*(c*gamma k)⁻¹*(d*gamma l)⁻¹ =
      crossing k l * (a*(gamma k*b*(gamma k)⁻¹)*(gamma l*c*(gamma l)⁻¹)⁻¹*d⁻¹) := by
  calc
    _ = (a*gamma k*b)*(gamma l*(gamma k)⁻¹)*c⁻¹*(gamma l)⁻¹*d⁻¹ := by group
    _ = _ := by rw [crossing_inverse,← mul_assoc,← crossing_center]; group

variable [NeZero n]

theorem wind_other (x : Site n) (i j : Fin 4) (h : i ≠ j) :
    wind (advance x i) j = wind x j := by
  have e : coord (advance x i) j = coord x j := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  rw [wind,e]
  rfl

def coverSquare (A : Config n) (x : Site n) (i j : Fin 4) : U :=
  let g := gamma (wind x i)
  let h := gamma (wind x j)
  unitaryLink (A (x,i)) * (g*unitaryLink (A (advance x i,j))*g⁻¹) *
    (h*unitaryLink (A (advance x j,i))*h⁻¹)⁻¹ * (unitaryLink (A (x,j)))⁻¹

theorem plaquette_conversion (A : Config n) (x : Site n) (i j : Fin 4) (h : i ≠ j) :
    plaquette (seam A) x i j =
      ((crossing (wind x i) (wind x j) * coverSquare A x i j : U) : Mat) := by
  change ((unitaryLink (seam A (x,i)) * unitaryLink (seam A (advance x i,j)) *
    (unitaryLink (seam A (advance x j,i)))⁻¹ * (unitaryLink (seam A (x,j)))⁻¹ : U) : Mat) = _
  rw [seam_matrix,seam_matrix,seam_matrix,seam_matrix,wind_other x i j h,wind_other x j i h.symm,
    twisted_square]
  rfl

omit [NeZero n] in
theorem double_crossing (x : Site n) (a : (coord x 0).val+1=n) (b : (coord x 1).val+1=n) :
    crossing (wind x 0) (wind x 1) = centralMinus := by
  simp [wind,a,b,crossing,Pi.single_apply]

def reflected (x : Vec) : Vec := ![x 0,x 1,-x 2,x 3]
def winding (k : Shift) : Shift := ![k 0,k 1,-k 2,k 3]

theorem gamma_reflect (k : Shift) : gamma (winding k) = gamma k := rfl

theorem shift_reflect (k : Shift) (x : Vec) :
    reflected (shiftVec k x) = shiftVec (winding k) (reflected x) := by
  funext j
  fin_cases j <;> simp [reflected,shiftVec,winding,add_comm]

def modelLink (x y : Vec) (k : Shift) (u : U) (hu : SU u) : SU2 :=
  special (nativeLiftedLink (fun _ => 1) (reflected x) (reflected y) (winding k) 0 u)
    (nativeLiftedLink_SU _ (fun _ => suSubgroup.one_mem) _ _ _ _ _ hu)

theorem model_transport (x y : Vec) (k : Shift) (u : U) (hu : SU u) :
    unitaryLink (modelLink x y k u hu) * gamma k =
      u * Omega (winding k) (reflected x) := by
  have a : gamma 0 = 1 := by simp [gamma]
  have b : Omega 0 (reflected y) = 1 := by simp [Omega,theta,diagonalU_zero]
  rw [modelLink,special_unit,nativeLiftedLink,
    NativeMagneticAdmissibleLift947.framedLink,nativeFrame,nativeFrame,
    NativeMagneticAdmissibleLift947.reframe,NativeMagneticAdmissibleLift947.reframe,
    a,b,gamma_reflect]
  group

theorem model_twist (x y : Vec) (k l : Shift) (u : U) :
    nativeLiftedLink (fun _ => 1) (reflected x) (reflected y)
        (winding l + winding k) (winding l + 0)
        (Omega (winding l) (shiftVec 0 (reflected y)) * u *
          (Omega (winding l) (reflected (shiftVec k x)))⁻¹) =
      gamma l * nativeLiftedLink (fun _ => 1) (reflected x) (reflected y) (winding k) 0 u *
        (gamma l)⁻¹ := by
  rw [shift_reflect,nativeLiftedLink_twist,gamma_reflect]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.special_unit
#print axioms XuGap.MagneticGrid.unitary_product
#print axioms XuGap.MagneticGrid.seam_matrix
#print axioms XuGap.MagneticGrid.seam_spin
#print axioms XuGap.MagneticGrid.crossing_center
#print axioms XuGap.MagneticGrid.crossing_order
#print axioms XuGap.MagneticGrid.crossing_inverse
#print axioms XuGap.MagneticGrid.twisted_square
#print axioms XuGap.MagneticGrid.wind_other
#print axioms XuGap.MagneticGrid.plaquette_conversion
#print axioms XuGap.MagneticGrid.double_crossing
#print axioms XuGap.MagneticGrid.gamma_reflect
#print axioms XuGap.MagneticGrid.shift_reflect
#print axioms XuGap.MagneticGrid.model_transport
#print axioms XuGap.MagneticGrid.model_twist
