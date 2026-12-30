import Regularity.PeriodCell

/-!
# The actual microscopic sampling and terminal physical side
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

variable {N : ℕ} {P : ℝ}

variable {t d : ℝ} {φ ψ : Vec → ℝ}

open XuGap.ActualFiniteSU2OverlapU01 (coord)

def centeredSite (u : Micro S) (i : Site u.side) : Vec :=
  fun j => u.spacing*((coord i j).val-(u.side:ℝ)/2)

theorem sample_point (u : Micro S) (i : Site u.side) :
    physicalPoint S.period (unitSite i) = centeredSite u i := by
  have h : (u.side:ℝ) ≠ 0 := (Nat.cast_pos.mpr (micro_side u)).ne'
  funext j
  have e : unitSite i j = ((coord i j).val:ℝ) / u.side := by fin_cases j <;> rfl
  simp only [physicalPoint,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,originCell,centeredSite,e,
    ←micro_period u]
  field_simp
  ring

theorem physical_sampling (q : fits S.period f) (u : Micro S) :
    testAt u.side (periodize S.period f) = f ∘ centeredSite u := by
  rw [period_samples S.period_pos q]
  exact funext fun i => congrArg f (sample_point u i)

theorem terminal_period (Y : Boxes S) :
    S.period = (3:ℝ)^(periodIndex S.x Y.i) := by
  rw [MagneticScales.period,Y.side,Y.spacing,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have p : 0 < ((32*3^Y.i:ℕ):ℝ) := by positivity
  field_simp

theorem large_period (T D : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (S : MagneticScales), S.x = x → ∀ Y : Boxes S,
      ((32*3^Y.i:ℕ):ℝ) ≤ T*blockRadius x → D ≤ S.period := by
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 3)
  filter_upwards [period_delay T k] with x u S v Y z
  rw [terminal_period Y,v]
  exact h.le.trans (pow_le_pow_right₀ (by norm_num) (u _ z).le)

theorem micro_deep (Y : Boxes S) (l j : ℕ) : j < (Y.fixed l j).side := by
  have e : (Y.fixed l j).side = S.n*3^(Y.k*Y.N j) := by
    change S.n*(3^Y.k)^(Y.N j) = _
    rw [pow_mul]
  rw [e]
  have h : j ≤ Y.k*Y.N j := (Y.deeper.id_le j).trans (Nat.le_mul_of_pos_left _ Y.kpos)
  exact h.trans_lt ((Nat.lt_pow_self (by decide : 1 < 3)).trans_le
    (Nat.le_mul_of_pos_left _ S.hn))

#print axioms XuGap.MagneticGrid.Regularity.centeredSite
#print axioms XuGap.MagneticGrid.Regularity.sample_point
#print axioms XuGap.MagneticGrid.Regularity.physical_sampling
#print axioms XuGap.MagneticGrid.Regularity.terminal_period
#print axioms XuGap.MagneticGrid.Regularity.large_period
#print axioms XuGap.MagneticGrid.Regularity.micro_deep

end XuGap.MagneticGrid.Regularity
