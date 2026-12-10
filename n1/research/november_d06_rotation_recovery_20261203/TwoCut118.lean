import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! R118 finite arithmetic for the full-electric selective path cutoff.
The integer first-return recurrence and analytic transfer are separately checked. -/
namespace D06R118TwoCut
def price (j d : ℝ) := 4*j*d+2*d^2+3*d
noncomputable def budget (l m : ℝ) := 27/100*l+39/10*m

theorem carry (j d D : ℝ) :
 price (j+d) D + price j d = price j (D+d) := by unfold price; ring

theorem full_abel (j d D t : ℝ) (hj : 0≤j) (hd : 0≤d) (ht : t≤2) :
 2*price (j+d) D+t*price j d ≤ 2*price j (D+d) := by
 have hp : 0≤price j d := by unfold price; positivity
 rw [←carry j d D]; nlinarith [mul_nonneg (sub_nonneg.mpr ht) hp]

theorem amgm (l m : ℝ) :
 (1053/250)*l*m ≤ (budget l m)^2 := by
 unfold budget; nlinarith [sq_nonneg ((27/100)*l-(39/10)*m)]

theorem cutoff_visit (l m β : ℝ) (hl : 0≤l)
 (h : budget l m ≤ (3/5)*β) : m ≤ (2/13)*β := by
 unfold budget at h; linarith

theorem bill (l m β : ℝ) (hl : 0≤l) (hm : 0≤m)
 (h : budget l m ≤ (3/5)*β) :
 (67/10)*l*m ≤ (96/100)*(budget l m)*β := by
 have hg : 0≤budget l m := by unfold budget; positivity
 have hb : 0≤β := by linarith
 have hp := mul_nonneg (sub_nonneg.mpr h) hg
 have hpos := mul_nonneg hg hb
 nlinarith only [amgm l m, hp, hpos]

theorem thermal_large_constant :
 (2:ℝ)+(1/2)*(53/100)*(4/(95/100))^2 < (67/10) := by norm_num

theorem angle_domain : (4:ℝ)*(16/100)/(95/100)<7/10 := by norm_num

theorem exact_return_prefix :
 (30450936466361887014075798233067778755298636336318370667450621:
 ℚ)/1677721600000000000000000000000000000000000000000000000000000000 < 182/10000 := by norm_num

theorem exact_return_tail :
 (141948996:ℚ)/(5^16)*(37/40)^29 / (1-37/40) < 13/10000 := by norm_num

theorem geometric_return (h t : ℝ) (hh : h<182/10000) (ht : t<13/10000) :
 50*(h+t)<1 := by linarith

theorem rate_calendar : (8:ℚ)*(3/5)-1>3 := by norm_num

#print axioms carry
#print axioms full_abel
#print axioms amgm
#print axioms cutoff_visit
#print axioms bill
#print axioms thermal_large_constant
#print axioms angle_domain
#print axioms exact_return_prefix
#print axioms exact_return_tail
#print axioms geometric_return
#print axioms rate_calendar
end D06R118TwoCut
