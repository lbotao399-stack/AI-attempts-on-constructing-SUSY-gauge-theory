import TranslatedColumns
import XuGap.CompactProduct

/-!
# Locality on the double compression from smeared core identities

Apply the full anticommutator on each smooth input P₁v.
Only the external left leg is projected when undoing the time average.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    {R : ℝ} {x : Spatial → Spacetime} {A A' : Point s}
    {B : Spacetime → Ops D} {b : ContDiffBump (0:ℝ)}

theorem line_column (f : TimeTest)
    (hb : ∀ y, (B y).act = (Chart.line y).smear g pos A f) (v : H) :
    Continuous (fun y => s.right zero_le_one (B y) v) := by
  have eq (y : Spacetime) : shifted m y (B 0) = B y :=
    line_shift g pos A 0 y f (hb 0) (by rw [zero_add,hb])
  exact (column_continuous m (B 0) v).congr (fun y => by rw [eq])

omit [CompleteSpace H] in
theorem anti (A B : Ops D)
    (comm : A.dagger.act * B.act = (-1:ℂ) • (B.act * A.dagger.act)) (v : D) :
    ⟪A.act v,B.act v⟫_ℂ + ⟪B.dagger.act v,A.dagger.act v⟫_ℂ = 0 := by
  have h : A.dagger.act (B.act v) = -(B.act (A.dagger.act v)) := by
    change (A.dagger.act * B.act) v = _
    rw [comm,LinearMap.smul_apply,neg_one_smul,Module.End.mul_apply]
  rw [A.pair,B.dagger.pair,B.involution,h,inner_neg_right,neg_add_cancel]

def columns (hx : Continuous x)
    (hb : ∀ y, (B y).act = (Chart.line y).smear g pos A (timeBump b))
    (hc : ∀ y, (B y).dagger.act = (Chart.line y).smear g pos A' (timeBump b))
    (loc : ∀ z y, R < ‖y-z‖ → (B (x z)).dagger.act * (B (x y)).act =
      (-1:ℂ) • ((B (x y)).act * (B (x z)).dagger.act)) :
    OddBand H R (price A.cost A.order (timeBump b)) (price A'.cost A'.order (timeBump b)) where
  A y := s.right zero_le_one (B (x y))
  B y := s.right zero_le_one (B (x y)).dagger
  contA v := (line_column g pos _ hb v).comp hx
  contB v := (line_column g pos (B := fun z => (B z).dagger) _ hc v).comp hx
  boundA y := read_bound g pos A (x y) _ _ (hb _)
  boundB y := read_bound g pos A' (x y) _ _ (hc _)
  locality z y hy v := anti _ _ (loc z y hy) (s.cut.core zero_le_one v)

theorem projected (hb : ∀ y, (B y).act = (Chart.line y).smear g pos A (timeBump b))
    (y : Spacetime) :
    s.P 1 * s.right zero_le_one (B y) =
      ∫ t, b.normed volume t • ((left g).U t * (m.tr 1).orbit (A.block 1) y * (right g).U t) := by
  have he : s.P 1 * s.right zero_le_one (B y) =
      ∫ t, timeBump b t • (m.tr 1).orbit (A.block 1) (y+t • basis 0) := by
    ext v
    apply ext_inner_left ℂ
    intro u
    change ⟪u,s.P 1 ((B y).act (s.cut.core zero_le_one v) : H)⟫_ℂ = _
    rw [← s.cut.hermitian 1 zero_le_one,hb]
    exact (Chart.line y).cut_form g pos A (timeBump b) 1 zero_lt_one u v
  rw [he]
  apply integral_congr_ae
  filter_upwards with t
  rw [time g]
  exact Complex.coe_smul _ _

def localityCost (R C C' : ℝ) (n n' : ℕ) (b : ContDiffBump (0:ℝ)) :=
  2 * oddConstant R (price C n (timeBump b)) (price C' n' (timeBump b)) spatialKernel

theorem cost_nonneg (R C C' : ℝ) (n n' : ℕ) (b : ContDiffBump (0:ℝ)) :
    0 ≤ localityCost R C C' n n' b := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem local_box (hx : Continuous x) (short : 4*1*b.rOut ≤ 1)
    (hb : ∀ y, (B y).act = (Chart.line y).smear g pos A (timeBump b))
    (hc : ∀ y, (B y).dagger.act = (Chart.line y).smear g pos A' (timeBump b))
    (loc : ∀ z y, R < ‖y-z‖ → (B (x z)).dagger.act * (B (x y)).act =
      (-1:ℂ) • ((B (x y)).act * (B (x z)).dagger.act))
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    ‖∫ y, boxKernel spatialKernel w 0 y • (m.tr 1).orbit (A.block 1) (x y)‖ ≤
      localityCost R A.cost A'.cost A.order A'.order b * √(w 0 * w 1 * w 2) := by
  let a := columns g pos hx hb hc loc
  exact a.remove (((m.tr 1).differentiable (A.block 1)).continuous.comp hx)
    (fun _ => (m.tr 1).bound _ _) _ (s.cut.contract 1 zero_le_one)
    (left g) (right g) b short (fun y => projected g pos hb (x y)) spatialKernel hw 0

#print axioms XuGap.EnergyUnits.line_column
#print axioms XuGap.EnergyUnits.anti
#print axioms XuGap.EnergyUnits.projected
#print axioms XuGap.EnergyUnits.cost_nonneg
#print axioms XuGap.EnergyUnits.local_box
end EnergyUnits
end XuGap
