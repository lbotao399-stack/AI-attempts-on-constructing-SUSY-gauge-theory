import LocalBounds.UnitLine
import LocalBounds.UnitRegion
import LocalBounds.TimeFamilies

/-!
# Graded locality for time lines in the scaled energy sector

Only the original spacetime locality of the same physical field
family is used. Both tests are pulled back through the same scale.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    {A : Point s} {Δ C : ℝ} {d : ℕ} (h : pointLow A Δ C) (hd : Δ ≤ d)
    (hr : 1 ≤ r)

theorem Compose.unit_smear_line (f : TimeTest) (x : Spacetime) :
    (Temporal.atPoint (unitGenerators g (zero_lt_one.trans_le hr))
      (unit_positive s (zero_lt_one.trans_le hr) pos) (unitPoint h hd hr) x).smear f =
      (↑(r^Δ) : ℂ) • (Temporal.atPoint g pos A (r • x)).smear (timeDilate f r⁻¹) :=
  congrArg Ops.act (unit_line g pos h hd hr f x)

variable {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S} {F : PointFamily m Λ}

theorem Compose.unit_local (loc : F.Local g pos t) {a b : Λ}
    {Δ' C' : ℝ} {d' : ℕ}
    (ha : pointLow (F.point a) Δ C) (hb : pointLow (F.point b) Δ' C')
    (hda : Δ ≤ d) (hdb : Δ' ≤ d') (hr : 1 ≤ r)
    {O V : Set Spacetime} (ho : IsOpen O) (hv : IsOpen V) (sep : Apart O V)
    (x y : Spacetime) (p q : TimeTest) (hp : ∀ u, p u ≠ 0 → x + u • basis 0 ∈ O)
    (hq : ∀ u, q u ≠ 0 → y + u • basis 0 ∈ V) :
    let gr := unitGenerators g (zero_lt_one.trans_le hr)
    let pr := unit_positive s (zero_lt_one.trans_le hr) pos
    let X := (Temporal.atPoint gr pr (unitPoint ha hda hr) x).smear p
    let Y := (Temporal.atPoint gr pr (unitPoint hb hdb hr) y).smear q
    X * Y = gradePhase (F.parity a) (F.parity b) • (Y * X) := by
  let h₀ := zero_lt_one.trans_le hr
  have step := time_line_local g pos t F loc (unit_open r ho) (unit_open r hv)
    (unit_apart h₀ sep) a b (r • x) (r • y) (timeDilate p r⁻¹) (timeDilate q r⁻¹)
    (unit_inside h₀ hp) (unit_inside h₀ hq)
  dsimp only
  rw [unit_smear_line,unit_smear_line,smul_mul_assoc,mul_smul_comm,
    smul_mul_assoc,mul_smul_comm,step]
  simp only [smul_smul,mul_comm,mul_left_comm,mul_assoc]

#print axioms XuGap.Compose.unit_smear_line
#print axioms XuGap.Compose.unit_local
end XuGap
