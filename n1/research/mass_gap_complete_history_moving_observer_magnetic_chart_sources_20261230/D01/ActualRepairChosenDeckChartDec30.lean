import XuGap.ActualSU2HaarU01
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith


/-! Local actual SU(2) directed tree sign-chart algebra. The selector
covariance is the exact odd sign property on site center changes, and
the route list is supplied by the actual instructed tree. No existence
of the original whole repair/fit or equivalence to an old net. -/
namespace XuGap.ActualRepairCenterChartDec30
noncomputable section
abbrev G := XuGap.ActualSU2HaarU01.SU2
universe u v
variable {V : Type u} {E : V → V → Type v}
def EdgeField (E : V → V → Type v) := ∀ x y, E x y → G

inductive Route (E : V → V → Type v) : V → V → Type (max u v)
| nil (x : V) : Route E x x
| snoc {r x y : V} : Route E r x → E x y → Route E r y

def gauge (W : EdgeField E) (h : V → G) : EdgeField E :=
  fun x y e => h x * W x y e * (h y)⁻¹

def frame (s : G → G) (W : EdgeField E) : {r x : V} → Route E r x → G
| _, _, .nil _ => 1
| _, _, .snoc (x := x) (y := y) q e => frame s W q * s (W x y e)

theorem frame_cov (s : G → G) (W : EdgeField E) (h : V → G)
    (hs : ∀ x y (e : E x y), s (gauge W h x y e) =
      h x * s (W x y e) * (h y)⁻¹)
    {r x : V} (q : Route E r x) :
    frame s (gauge W h) q = h r * frame s W q * (h x)⁻¹ := by
  induction q with
  | nil => simp [frame]
  | @snoc x y q e ih =>
    simp only [frame, hs, ih]
    group

def chart (s : G → G) (W : EdgeField E) {r : V}
    (paths : ∀ x, Route E r x) : EdgeField E :=
  gauge W (fun x => frame s W (paths x))

theorem chart_eq (s : G → G) (W : EdgeField E) (h : V → G)
    (hs : ∀ x y (e : E x y), s (gauge W h x y e) =
      h x * s (W x y e) * (h y)⁻¹)
    {r : V} (paths : ∀ x, Route E r x)
    (hc : ∀ a : G, h r * a = a * h r) :
    chart s (gauge W h) paths = chart s W paths := by
  funext x y e
  change frame s (gauge W h) (paths x) * (h x * W x y e * (h y)⁻¹) *
      (frame s (gauge W h) (paths y))⁻¹ =
    frame s W (paths x) * W x y e * (frame s W (paths y))⁻¹
  rw [frame_cov s W h hs (paths x), frame_cov s W h hs (paths y)]
  calc
    _ = h r * (frame s W (paths x) * W x y e * (frame s W (paths y))⁻¹) *
        (h r)⁻¹ := by group
    _ = _ := by rw [hc]; group

def restoreRepair (F : EdgeField E → EdgeField E) (s : G → G)
    (W : EdgeField E) {r : V} (paths : ∀ x, Route E r x) : EdgeField E :=
  gauge (F (chart s W paths)) (fun x => (frame s W (paths x))⁻¹)

theorem restoreRepair_cov (F : EdgeField E → EdgeField E)
    (s : G → G) (W : EdgeField E) (h : V → G)
    (hs : ∀ x y (e : E x y), s (gauge W h x y e) =
      h x * s (W x y e) * (h y)⁻¹)
    {r : V} (paths : ∀ x, Route E r x)
    (hc : ∀ a : G, h r * a = a * h r) :
    restoreRepair F s (gauge W h) paths =
      gauge (restoreRepair F s W paths) h := by
  have hh := chart_eq s W h hs paths hc
  funext x y e
  unfold restoreRepair
  rw [hh]
  change (frame s (gauge W h) (paths x))⁻¹ *
    F (chart s W paths) x y e * ((frame s (gauge W h) (paths y))⁻¹)⁻¹ =
    h x * ((frame s W (paths x))⁻¹ * F (chart s W paths) x y e *
    ((frame s W (paths y))⁻¹)⁻¹) * (h y)⁻¹
  rw [frame_cov s W h hs (paths x), frame_cov s W h hs (paths y)]
  have hComm := hc (F (chart s W paths) x y e)
  have hInner : (h r)⁻¹ * F (chart s W paths) x y e * h r = F (chart s W paths) x y e := by
    rw [mul_assoc, ← hComm]
    simp
  calc
    _ = h x * (frame s W (paths x))⁻¹ *
      ((h r)⁻¹ * F (chart s W paths) x y e * h r) *
      frame s W (paths y) * (h y)⁻¹ := by group
    _ = _ := by rw [hInner]; group

end
end XuGap.ActualRepairCenterChartDec30
#print axioms XuGap.ActualRepairCenterChartDec30.frame_cov
#print axioms XuGap.ActualRepairCenterChartDec30.chart_eq
#print axioms XuGap.ActualRepairCenterChartDec30.restoreRepair_cov


namespace XuGap.ActualRepairOddSignDec30
noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualSU2HaarU01

private theorem minus_mem : -(1 : Mat2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.2
    simp
  · simp [Matrix.det_fin_two]

def centerMinus : SU2 := Classical.choose (mat_surjective_special (-(1:Mat2)) minus_mem)

theorem center_mat : mat centerMinus = -(1:Mat2) :=
  Classical.choose_spec (mat_surjective_special (-(1:Mat2)) minus_mem)

theorem mat_mul (u v : SU2) : mat (u*v) = mat u * mat v := rfl

theorem center_sq : centerMinus * centerMinus = 1 := by
  apply mat_injective
  rw [mat_mul,center_mat]
  change -(1:Mat2) * -(1:Mat2) = 1
  simp

theorem center_comm (u:SU2) : centerMinus*u=u*centerMinus := by
  apply mat_injective
  rw [mat_mul,mat_mul,center_mat]
  simp

theorem center_inverse : centerMinus⁻¹ = centerMinus := by
  calc
    centerMinus⁻¹ = centerMinus⁻¹ * (centerMinus * centerMinus) := by rw [center_sq,mul_one]
    _ = centerMinus := by group

def lexPos (a b c d : ℝ) : Prop :=
  0<a ∨ (a=0 ∧ (0<b ∨ (b=0 ∧ (0<c ∨ (c=0 ∧ 0<d)))))

theorem lex_neg {a b c d:ℝ} (h : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0)) :
    lexPos (-a) (-b) (-c) (-d) ↔ ¬ lexPos a b c d := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have h1 : ¬0<a := by linarith
    have h2 : 0 < -a := by linarith
    simp [lexPos, ha.ne, h1, h2]
  · subst a
    rcases lt_trichotomy b 0 with hb|hb|hb
    · have h1 : ¬0<b := by linarith
      have h2 : 0 < -b := by linarith
      simp [lexPos, hb.ne, h1, h2]
    · subst b
      rcases lt_trichotomy c 0 with hc|hc|hc
      · have h1 : ¬0<c := by linarith
        have h2 : 0 < -c := by linarith
        simp [lexPos, hc.ne, h1, h2]
      · subst c
        have hd : d ≠ 0 := by simpa using h
        rcases lt_or_gt_of_ne hd with hd'|hd'
        · have h1 : ¬0<d := by linarith
          have h2 : 0 < -d := by linarith
          simp [lexPos,h1,h2]
        · have h1 : ¬0 < -d := by linarith
          simp [lexPos,hd',h1]
      · have h1 : ¬0 < -c := by linarith
        simp [lexPos,hc,hc.ne',h1]
    · have h1 : ¬0 < -b := by linarith
      simp [lexPos,hb,hb.ne',h1]
  · have h1 : ¬0 < -a := by linarith
    simp [lexPos,ha,ha.ne',h1]

def a (u:SU2) := (mat u 0 0).re
def b (u:SU2) := (mat u 0 0).im
def c (u:SU2) := (mat u 1 0).re
def d (u:SU2) := (mat u 1 0).im

theorem coords_nonzero (u:SU2) : ¬(a u=0 ∧ b u=0 ∧ c u=0 ∧ d u=0) := by
  rintro ⟨ha,hb,hc,hd⟩
  have h00 : mat u 0 0 = 0 := by
    apply Complex.ext
    · simpa [a] using ha
    · simpa [b] using hb
  have h10 : mat u 1 0 = 0 := by
    apply Complex.ext
    · simpa [c] using hc
    · simpa [d] using hd
  have hU := congrArg (fun A:Mat2 => A 0 0) u.val.property.1
  change ((mat u)ᴴ * mat u) 0 0 = (1:Mat2) 0 0 at hU
  simp [Matrix.mul_apply,Fin.sum_univ_two,h00,h10] at hU

def Pos (u:SU2) : Prop := lexPos (a u) (b u) (c u) (d u)

theorem pos_center (u:SU2) : Pos (centerMinus*u) ↔ ¬Pos u := by
  unfold Pos a b c d
  rw [mat_mul,center_mat]
  simp only [neg_mul,one_mul,Matrix.neg_apply,Complex.neg_re,Complex.neg_im]
  exact lex_neg (coords_nonzero u)

def selector (u:SU2) : SU2 := by
  classical
  exact if Pos u then 1 else centerMinus

theorem selector_odd (u:SU2) : selector (centerMinus*u) = centerMinus*selector u := by
  classical
  unfold selector
  rw [show Pos (centerMinus*u) = ¬Pos u from propext (pos_center u)]
  by_cases h:Pos u <;> simp [h,center_sq]

theorem selector_cov (x y u:SU2) (hx:x=1 ∨ x=centerMinus)
    (hy:y=1 ∨ y=centerMinus) :
    selector (x*u*y⁻¹) = x*selector u*y⁻¹ := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · simp
  · rw [one_mul,one_mul,center_inverse,←center_comm u,selector_odd,center_comm]
  · simp [selector_odd]
  · rw [center_inverse]
    have h1 : centerMinus * u * centerMinus = u := by rw [center_comm, mul_assoc, center_sq, mul_one]
    have h2 : centerMinus * selector u * centerMinus = selector u := by rw [center_comm, mul_assoc, center_sq, mul_one]
    rw [h1,h2]

theorem continuous_entry (i j:Fin 2) : Continuous (fun u:SU2 => mat u i j) := by
  have hm : Continuous mat := continuous_subtype_val.comp continuous_subtype_val
  exact (continuous_apply j).comp ((continuous_apply i).comp hm)

theorem pos_measurable : MeasurableSet {u:SU2 | Pos u} := by
  have ha : Continuous a := Complex.continuous_re.comp (continuous_entry 0 0)
  have hb : Continuous b := Complex.continuous_im.comp (continuous_entry 0 0)
  have hc : Continuous c := Complex.continuous_re.comp (continuous_entry 1 0)
  have hd : Continuous d := Complex.continuous_im.comp (continuous_entry 1 0)
  change MeasurableSet ({u:SU2 | 0<a u} ∪
    ({u:SU2 | a u=0} ∩ ({u:SU2 | 0<b u} ∪
      ({u:SU2 | b u=0} ∩ ({u:SU2 | 0<c u} ∪
        ({u:SU2 | c u=0} ∩ {u:SU2 | 0<d u}))))))
  exact (isOpen_lt continuous_const ha).measurableSet.union
    ((isClosed_eq ha continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const hb).measurableSet.union
        ((isClosed_eq hb continuous_const).measurableSet.inter
          ((isOpen_lt continuous_const hc).measurableSet.union
            ((isClosed_eq hc continuous_const).measurableSet.inter
              (isOpen_lt continuous_const hd).measurableSet)))))

theorem selector_measurable : Measurable selector := by
  classical
  exact Measurable.ite pos_measurable measurable_const measurable_const

end
end XuGap.ActualRepairOddSignDec30
#print axioms XuGap.ActualRepairOddSignDec30.center_sq
#print axioms XuGap.ActualRepairOddSignDec30.coords_nonzero
#print axioms XuGap.ActualRepairOddSignDec30.selector_cov
#print axioms XuGap.ActualRepairOddSignDec30.selector_measurable


namespace XuGap.ActualRepairChosenChartDec30
noncomputable section
open XuGap.ActualRepairCenterChartDec30
open XuGap.ActualRepairOddSignDec30
universe u v
variable {V : Type u} {E : V → V → Type v}
variable (W : EdgeField E) (h : V → G)
variable (hh : ∀ x, h x = 1 ∨ h x = centerMinus)
variable {r : V} (paths : ∀ x, Route E r x)
include hh

private theorem root_comm (a : G) : h r * a = a * h r := by
  rcases hh r with hr|hr
  · rw [hr,one_mul,mul_one]
  · rw [hr]
    exact center_comm a

/-- The literal chosen Borel sign selector fixes the actual cell chart
under every site-center change, for actual directed tree paths. -/
theorem actual_center_chart_eq :
    chart selector (gauge W h) paths = chart selector W paths :=
  chart_eq selector W h
    (fun x y e => selector_cov (h x) (h y) (W x y e) (hh x) (hh y))
    paths (root_comm h hh)

/-- Any fixed finite-net selector applied in this exact sign-fixed
chart and then restored is center covariant, with the same candidate
input. This does not identify the old unnormalized net law. -/
theorem actual_center_repair_cov (F : EdgeField E → EdgeField E) :
    restoreRepair F selector (gauge W h) paths =
      gauge (restoreRepair F selector W paths) h :=
  restoreRepair_cov F selector W h
    (fun x y e => selector_cov (h x) (h y) (W x y e) (hh x) (hh y))
    paths (root_comm h hh)

end
end XuGap.ActualRepairChosenChartDec30
#print axioms XuGap.ActualRepairChosenChartDec30.actual_center_chart_eq
#print axioms XuGap.ActualRepairChosenChartDec30.actual_center_repair_cov

namespace XuGap.ActualRepairDeckChartDec30
noncomputable section
open XuGap.ActualRepairCenterChartDec30
open XuGap.ActualRepairOddSignDec30
open XuGap.ActualRepairChosenChartDec30
universe u v
variable {V : Type u} {E : V → V → Type v}

def deckConj (U : EdgeField E) (γ : G) : EdgeField E :=
  fun x y e => γ * U x y e * γ⁻¹

def rightLiftFrame (g z : V → G) (γ : G) : V → G :=
  fun x => z x * g x * γ⁻¹

theorem lifted_gauge (U : EdgeField E) (g z : V → G) (γ : G) :
    gauge (deckConj U γ) (rightLiftFrame g z γ) = gauge (gauge U g) z := by
  funext x y e
  unfold gauge deckConj rightLiftFrame
  group

/-- The actual chosen cell sign-chart rule commutes with a true lifted
deck conjugation even when the right-lift Haar frame acquires a
site-dependent center sign. Same directed routes and first-fit net
in their transported cell chart. No independently redrawn frames. -/
theorem repaired_deck_cov (U : EdgeField E) (g z : V → G) (γ : G)
    (hz : ∀ x, z x = 1 ∨ z x = centerMinus)
    {r : V} (paths : ∀ x, Route E r x) (F : EdgeField E → EdgeField E) :
    gauge (restoreRepair F selector
      (gauge (deckConj U γ) (rightLiftFrame g z γ)) paths)
        (fun x => (rightLiftFrame g z γ x)⁻¹) =
      deckConj (gauge (restoreRepair F selector (gauge U g) paths)
        (fun x => (g x)⁻¹)) γ := by
  rw [lifted_gauge, actual_center_repair_cov (gauge U g) z hz paths F]
  funext x y e
  unfold gauge deckConj rightLiftFrame
  group

/-- Right lift transition for the actual projective product relation;
the crossed center element has its original physical SU(2) meaning. -/
theorem right_lift_transition (g γk γl γkl z : G)
    (hz : z = 1 ∨ z = centerMinus)
    (hprod : γkl = z * γl * γk) :
    g * γkl⁻¹ = z * g * γk⁻¹ * γl⁻¹ := by
  rw [hprod]
  rcases hz with rfl|rfl
  · simp
    group
  · calc
      _ = g * γk⁻¹ * γl⁻¹ * centerMinus⁻¹ := by group
      _ = _ := by
        rw [center_inverse, ←center_comm (g * γk⁻¹ * γl⁻¹)]
        group

end
end XuGap.ActualRepairDeckChartDec30
#print axioms XuGap.ActualRepairDeckChartDec30.lifted_gauge
#print axioms XuGap.ActualRepairDeckChartDec30.repaired_deck_cov
#print axioms XuGap.ActualRepairDeckChartDec30.right_lift_transition
