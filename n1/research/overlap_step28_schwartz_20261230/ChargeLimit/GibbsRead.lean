import ChargeLimit.GibbsRegion

/-! The rooted stationary center is read back exactly on the small chart. Product coordinate differences are controlled by actual chord distances. -/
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

lemma within (h : linkSq chord V < Z.radius) : Inside (point F V) (2 * Z.b) :=
  fun e => (Z.center F h e).trans (by linarith [Z.pos])

lemma read_center (h : linkSq chord V < Z.radius) :
    encode (data (point F V)) = L.lift F.s (data V) := by
  have hi := Z.widen (Z.within F h)
  have hf := group_fiber (T.fixed F (Z.low h))
  rw [T.projected F (Z.low h)] at hf
  have ha := T.chart_gap F (Z.low h) (field_norm T.fine hi) hf
  rw [field_eq T.fine hi] at ha
  by_contra hn
  linarith [Bounds.sq_pos hn]

lemma read_le {R : GaugeField (N*2)} (hu : Inside U (2*Z.b)) (hr : Inside R (2*Z.b)) :
    sq (encode (data U) - encode (data R)) ≤ 3 * Z.J^2 * distance U R := by
  rw [sq_links,distance,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have he (a : Fin 3) :
      (atLink (encode (data U) - encode (data R)) (x,d) a)^2 ≤
        (Z.J * ‖(U (x,d)).val-(R (x,d)).val‖)^2 := by
    have hh := (norm_le_pi_norm (log (U (x,d)) - log (R (x,d))) a).trans
      (Z.bound _ _ (hu (x,d)) (hr (x,d)))
    rw [Real.norm_eq_abs] at hh
    exact sq_le_sq.mpr (hh.trans (le_abs_self _))
  have k := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => he a)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    mul_pow,← mul_assoc] at k
  exact k

def scale := L.C * (3 * Z.J^2)
lemma scale_pos : 0 < Z.scale := mul_pos L.C_pos (mul_pos (by norm_num) (pow_pos Z.jp _))

lemma nearby (h : linkSq chord V < Z.radius) (hp : fermionLinks U = V) (hf : Forest.Fixed U)
    (hu : ∀ e, ‖(U e).val - (point F V e).val‖ < Z.b) :
    F.live U ∧ F.cost U - F.cost (point F V) ≤ Z.scale * distance U (point F V) := by
  have hi := Z.neighbor F h hu
  have hx := field_norm T.fine (Z.widen hi)
  have ha := T.input (Z.low h)
  have hg := group_fiber hf
  rw [hp] at hg
  have he := L.upper_gap F.hs hx (L.lift_le F.hs ha) (hg.sub (L.fiber F.hs ha)) (L.critical F.hs ha)
  have hw := F.chart _ hx
  rw [field_eq T.fine (Z.widen hi)] at hw
  have hd := Z.read_le hi (Z.within F h)
  rw [Z.read_center F h] at hd
  refine ⟨hw.1,?_⟩
  have h0 : F.cost (point F V) = _ := (F.chart _ (L.lift_le F.hs ha)).2
  rw [hw.2,h0,sub_sub_sub_cancel_right,scale,mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hd L.C_pos.le)

end Zone

end Control

end Coordinates

end ChargeLimit.Chart
