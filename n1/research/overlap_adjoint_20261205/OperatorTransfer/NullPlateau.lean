import NullDilation
import TestProduct
import OddPower

/-!
# Anisotropic shells and the two ends of the telescope

The initial multiplier fixes the joint band. A limit of the
shrinking cuts is fixed by every isotropic low pass. For a centered
local cut cyclicity therefore forces the limit to be zero.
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


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


def nullWindow : CompactTransfer := low (1/16) (by norm_num)

theorem window_one (k : Momentum) (hk : ‖k‖ ≤ 16) : nullWindow.f k = 1 := by
  rw [nullWindow,low_symbol]
  apply multiplier_plateau
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
  linarith

theorem window_support (k : Momentum) (hk : nullWindow.f k ≠ 0) : ‖k‖ ≤ 32 := by
  rw [nullWindow,low_symbol] at hk
  by_contra! ha
  apply hk
  apply multiplier_outside
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
  linarith

def nullShell : CompactTransfer where
  f k := nullWindow.f k - nullWindow.f (doubling k)
  smooth := nullWindow.smooth.sub (nullWindow.smooth.comp doubling.contDiff)
  compact := by
    simp only [sub_eq_add_neg]
    exact nullWindow.compact.add ((nullWindow.compact.comp_homeomorph doubling.toHomeomorph).comp_left
      (g := fun c : ℂ => -c) (by simp))

theorem nullShell_support : (0:Momentum) ∉ tsupport nullShell.f := by
  have h : ∀ᶠ k : Momentum in 𝓝 0, ‖k‖ ≤ 16 ∧ ‖doubling k‖ ≤ 16 := by
    refine ((continuous_norm.tendsto (0:Momentum)).eventually_le_const (by norm_num : ‖(0:Momentum)‖ < 16)).and ?_
    exact ((continuous_norm.comp doubling.continuous).tendsto (0:Momentum)).eventually_le_const
      (by simp)
  apply not_mem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [h] with k hk
  change nullWindow.f k - nullWindow.f (doubling k) = 0
  rw [window_one k hk.1,window_one _ hk.2,sub_self]

def radius (j : ℕ) : ℝ := (1/2:ℝ)^j

theorem radius_small (j : ℕ) : radius j ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold radius; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

def narrow (m : Motion s) (hd : det z (perp z) = 1) (he : 0 < e)
    (B : OpH) (j : ℕ) :=
  operatorTest m e (pullTest (zoom hd he (radius_small j).1) nullWindow) B

theorem narrow_diff (m : Motion s) (hd : det z (perp z) = 1) (he : 0 < e)
    (B : OpH) (j : ℕ) :
    narrow m hd he B j - narrow m hd he B (j+1) =
      operatorTest m e (pullTest (zoom hd he (radius_small j).1) nullShell) B := by
  rw [narrow,narrow,← transfer_line,← transfer_line,← transfer_line,← map_sub]
  apply congrArg (transferLine m e B)
  funext k
  change nullWindow.f (zoom hd he (radius_small j).1 k) -
    nullWindow.f (zoom hd he (radius_small (j+1)).1 k) = _
  have h : radius (j+1) = radius j / 2 := by rw [radius,radius,pow_succ]; ring
  have h₁ : zoom hd he (radius_small (j+1)).1 k = doubling (zoom hd he (radius_small j).1 k) := by
    convert zoom_half hd he (radius_small j).1 k using 2
    congr 1
  rw [h₁]
  rfl

#print axioms XuGap.EnergyUnits.window_one
#print axioms XuGap.EnergyUnits.window_support
#print axioms XuGap.EnergyUnits.nullShell_support
#print axioms XuGap.EnergyUnits.radius_small
#print axioms XuGap.EnergyUnits.narrow_diff
end EnergyUnits
end XuGap
