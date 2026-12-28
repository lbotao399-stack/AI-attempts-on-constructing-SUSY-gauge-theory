import LocalBounds.SplitLocal
/-! Restore both sides with powers of the physical Hamiltonian on
the given band. Degree zero is the projection, also off the band. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
local notation "OpH" => H →L[ℂ] H

def Compose.energyBand (s : Sector D) : ℕ → ℝ → OpH
  | 0 => s.P
  | n+1 => fun e => (s.P e + s.HP e) * energyBand s n e

theorem Compose.energy_band_core (s : Sector D) (he : 0 ≤ e) (n : ℕ) (u : H) :
    let a := ((1 + s.energy)^n) (s.cut.core he u)
    energyBand s n e u = (a:H) ∧ s.P e a = (a:H) := by
  induction n with
  | zero =>
    rw [pow_zero,Module.End.one_apply]
    exact ⟨rfl,s.cut.core_fixed he u⟩
  | succ n ih =>
    let x := ((1 + s.energy)^n) (s.cut.core he u)
    have hcut : s.cut.core he x = x := Subtype.ext ih.2
    have fixed : s.P e (s.energy x) = (s.energy x : H) :=
      (s.cut.reduce e he x).trans (congrArg (fun y => (s.energy y : H)) hcut)
    rw [pow_succ',Module.End.mul_apply,energyBand,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.add_apply,ih.1,ih.2,s.HP_apply he,hcut]
    exact ⟨rfl,(map_add (s.P e) (x:H) (s.energy x : H)).trans (congrArg₂ (· + ·) ih.2 fixed)⟩

theorem Compose.energy_band_cost (s : Sector D) (n : ℕ) (he : 0 ≤ e) :
    ‖energyBand s n e‖ ≤ (1+e)^n := by
  have ham : ‖s.HP e‖ ≤ e := by
    refine ContinuousLinearMap.opNorm_le_bound _ he fun u => ?_
    rw [s.HP_apply he,Submodule.norm_coe]
    exact (s.cut.low e he _ (s.cut.core_fixed he u)).trans
      (mul_le_mul_of_nonneg_left (s.cut.core_contract he u) he)
  induction n with
  | zero => simpa only [energyBand,pow_zero] using s.cut.contract e he
  | succ n ih =>
    rw [energyBand,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_add_le _ _).trans (add_le_add (s.cut.contract e he) ham)) ih
        (norm_nonneg _) (by positivity))

def Compose.restoreBand (s : Sector D) (n : ℕ) (e : ℝ) : (OpH) →L[ℂ] (OpH) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (energyBand s n e) (energyBand s n e)

theorem Compose.restore_band_cost (s : Sector D) (n : ℕ) (he : 0 ≤ e) :
    ‖restoreBand s n e‖ ≤ (1+e)^(n+n) := by
  have b := energy_band_cost s n he
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
  change ‖energyBand s n e * A * energyBand s n e‖ ≤ _
  refine ((norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))) b
      (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add]
  ring

theorem Compose.restore_growth (s : Sector D) (n : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ e, 0 < e → ‖restoreBand s n e‖ ≤ C * (1+e)^k :=
  ⟨1,n+n,zero_le_one,fun _ he => by rw [one_mul]; exact restore_band_cost s n he.le⟩

#print axioms XuGap.Compose.energy_band_core
#print axioms XuGap.Compose.energy_band_cost
#print axioms XuGap.Compose.restore_band_cost
#print axioms XuGap.Compose.restore_growth
end XuGap
