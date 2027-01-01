import ChargeLimit.ColdSlope

/-! Total coordinate mass and cutoff slope at both actual fiber extrema, uniformly in the period. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

namespace Control
variable {L : Bounds c} {T : Control L}

namespace Zone
variable (Z : Zone T) (F : Form L)

def gain := 3 * T.fine.C^2 * T.factor

lemma gain_pos : 0 < gain (T:=T) := by
  have := T.fine.large
  have := T.factor_pos
  unfold gain
  positivity

lemma lift_mass (h : linkSq chord V < Z.radius) :
    sq (L.lift F.s (data V)) ≤ gain (T:=T) * linkSq chord V := by
  have hm := mass_le T.fine (Z.widen (Z.within F h))
  rw [← Z.read_center F h,← mass,links_encode,gain,mul_assoc]
  exact hm.trans (mul_le_mul_of_nonneg_left (T.centered F (Z.low h)) (by positivity))

def charge := 4 * (L.C / L.radius * gain (T:=T))

lemma charge_pos : 0 < charge (T:=T) := by
  unfold charge
  exact mul_pos (by norm_num) (mul_pos (div_pos L.C_pos L.pos) gain_pos)

lemma cost_error (hb : 0 < β) (h : linkSq chord V < Z.radius) :
    |Tree.wilson (point F V) -
      (action c (4/β) (L.lift F.s (data V)) - action c (4/β) (0:Field N))| ≤
    charge (T:=T) * linkSq chord V / β := by
  have ha := T.input (Z.low h)
  rw [Bounds.split_cost,point,sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos
    (show (0:ℝ) < 4/β by positivity)]
  refine (mul_le_mul_of_nonneg_left (L.small_slope (L.lift_le F.hs ha))
    (by positivity : (0:ℝ) ≤ 4/β)).trans ?_
  have he := mul_le_mul_of_nonneg_left (Z.lift_mass F h) (div_pos L.C_pos L.pos).le
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 4/β)).trans ?_
  unfold charge
  exact le_of_eq (by ring)

end Zone

end Control

end Coordinates

end ChargeLimit.Chart
