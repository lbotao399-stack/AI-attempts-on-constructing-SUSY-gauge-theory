import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace SmoothTiltedCovariance
theorem axial_quartic : (-1/3:ℝ)^4+(2/3)^4+(2/3)^4=11/27 := by norm_num
theorem axial_direction_defect : ((11/27:ℝ)-1)/108= -4/729 := by norm_num
theorem alias_offset : (803/1539:ℝ)-44/81= -11/513 := by norm_num
theorem inverse_second_term (u q : ℝ) (hu : u≠0) (h : u-q/108≠0) :
    1/(u-q/108)-1/u = q/(108*u*(u-q/108)) := by
  have h2 : u*108-q ≠ 0 := by intro he; apply h; linarith
  field_simp [hu,h,h2]; ring
theorem scalar_covariance_match (cA cR s : ℝ) : cR+(s+cA-cR)=cA+s := by ring
theorem noise_strict (d s c : ℝ) (hs : c<s) (hd : -c≤d) : 0<s+d := by linarith
theorem baseline_energy (a b l : ℝ) (ha : 0≤a) (hb : 0≤b) (hl : 0<l) : l*a+b≥0 := by positivity
theorem nonzero_base_minimum (a b l : ℝ) (ha : 0<a) (hb : 0≤b) (hl : 0<l) : 0<l*a+b := by positivity
#print axioms axial_quartic
#print axioms axial_direction_defect
#print axioms alias_offset
#print axioms inverse_second_term
#print axioms scalar_covariance_match
#print axioms noise_strict
#print axioms baseline_energy
#print axioms nonzero_base_minimum
end SmoothTiltedCovariance
