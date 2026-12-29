import XuGap.OriginalShortPole851
import Mathlib.Tactic.Linarith
namespace XuGap.NativeSchwartz
noncomputable section
variable (r A d p D u C c U:ℝ)
 (hr:0<r)(hr1:r≤1)(hC:0≤C)(hc:0<c)
 (hA:|A-1|≤C*r^2)(hD:c*r^2≤D)
 (hd:|d-p|≤C*r^3)(hDen:|D-r^2/2|≤C*r^4)(hp:|p|≤r)(hu:|u|≤U)
include hr hr1 hC hc hA hD hd hDen hp hu in
/-- Original uniform history pole remainder. Given the literal
Taylor budgets for A,d,D and bounded other aliases u, the difference
from the continuum 2p/r² singular term is bounded, without omitting
any original alias or changing the normalizing history. -/
theorem originalShortPoleRemainder851:
    |u+A*d/D-2*p/r^2|≤U+((C+4)*C/c)*r:=by
  have hDp:0<D:=(by positivity : 0<c*r^2).trans_le hD
  have hr2:r^2≠0:=by positivity
  have hAb:|A|≤1+C:=by
    calc
      |A|=|(A-1)+1|:=by ring_nf
      _≤|A-1|+|1|:=abs_add _ _
      _≤_:=by
        have hrr:r^2≤1:=by nlinarith
        rw [abs_one]
        linarith [hA,mul_le_mul_of_nonneg_left hrr hC]
  have hn:|A*d-p|≤(C+2)*C*r^3:=by
    rw [show A*d-p=A*(d-p)+(A-1)*p by ring]
    apply (abs_add _ _).trans
    rw [abs_mul,abs_mul]
    have h1:|A| * |d-p|≤(1+C)*(C*r^3):=
      mul_le_mul hAb hd (abs_nonneg _) (by positivity)
    have h2:|A-1| * |p|≤(C*r^2)*r:=mul_le_mul hA hp (abs_nonneg _) (by positivity)
    linarith [h1,h2]
  have hterm:|A*d/D-p/D|≤((C+2)*C/c)*r:=by
    rw [←sub_div,abs_div,abs_of_pos hDp]
    apply (div_le_iff₀ hDp).mpr
    apply hn.trans
    have hh:=mul_le_mul_of_nonneg_left hD (show 0≤((C+2)*C/c)*r by positivity)
    have he:((C+2)*C/c)*r*(c*r^2)=(C+2)*C*r^3:=by field_simp;ring
    simpa [he] using hh
  have hterm2:|p/D-2*p/r^2|≤(2*C/c)*r:=by
    rw [show p/D-2*p/r^2=(-2*p*(D-r^2/2))/(D*r^2) by field_simp;ring]
    rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_pos (by positivity:D*r^2>0)]
    apply (div_le_iff₀ (by positivity:D*r^2>0)).mpr
    have hh:=mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num:0≤(2:ℝ))) hDen (abs_nonneg _) (by positivity:0≤2*r)
    apply hh.trans
    have h:=mul_le_mul_of_nonneg_right hD (show 0≤(2*C/c)*r*r^2 by positivity)
    have he:c*r^2*((2*C/c)*r*r^2)=2*r*(C*r^4):=by field_simp;ring
    rw [he] at h
    convert h using 1
    ring
  rw [show u+A*d/D-2*p/r^2=u+((A*d/D-p/D)+(p/D-2*p/r^2)) by ring]
  calc
    _≤ |u|+|(A*d/D-p/D)+(p/D-2*p/r^2)|:=abs_add _ _
    _≤ U+(|A*d/D-p/D|+|p/D-2*p/r^2|):=add_le_add hu (abs_add _ _)
    _≤ U+(((C+2)*C/c)*r+(2*C/c)*r):=add_le_add_left (add_le_add hterm hterm2) _
    _=_:=by ring
#print axioms originalShortPoleRemainder851
end
end XuGap.NativeSchwartz
