import Cutoff.Integral
import Cutoff.Comparison
import YM.CF.Vale.Honor

/-! # The vacuum with the gauge action and mass parameter of the bare density -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e)
open YM.WilsonStartup YM.CF.Vale
variable {t : ℝ} (r : t ≤ 1/480) (A : RG.Clip) (β : ℝ)
open Classical

lemma fine_energy_ct (N : Side) :
    Continuous (fun U : GaugeField N => Wilson.energy (G:=SU.group) (n:=N)
      (fun i => toE (U i))) :=
  Wilson.energy_cont.comp (continuous_pi fun i => continuous_link.comp (continuous_apply i))

lemma startup_ct (N : Side) :
    Continuous (fun U : GaugeField (N*2) => β * (Wilson.energy (G:=SU.group) (n:=N*2)
      (fun i => toE (U i)) - Design.bulk A * correction U)) :=
  continuous_const.mul ((fine_energy_ct _).sub (continuous_const.mul correction_ct))

lemma reflected_action :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    (fun U => S (configuration _ U)) =
      fun U : GaugeField (Domain m B) => β * (Wilson.energy (G:=SU.group) (n:=Domain m B)
      (fun i => toE (U i)) - Design.bulk A * correction U) := by
  funext U
  exact congrArg (β * ·) (symmetrized A U)

include r

theorem startup_all {N : Side} {O : GaugeField (N*2) → Grassmann N} (v : Tame O) :
    IntegrableOn (fun U => (Real.exp (-(β * (Wilson.energy (G:=SU.group) (n:=N*2)
      (fun i => toE (U i)) - Design.bulk A * correction U))):ℂ) * reading O U)
        (hard N t) (gaugeMeasure (N*2)) :=
  hard_integrable r (startup_ct A β N) v

theorem bare_startup (f : Config SU.group (Domain m B) → ℂ) :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    (∫ W, f W.1 * beamZ (mid m B) (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0)
        ∂city (mid m B)) * massIntegral (mid m B) =
      startup A β t (fun U => f (configuration _ U) • 1) := by
  intro S
  refine (masked_integral P babyM rfl r S f).trans ?_
  unfold startup
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [show S (configuration _ U) = _ from congrFun (reflected_action A β) U]

theorem bareZ (p : 0 < t) :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    0 < (∫ W, beamZ (mid m B) (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0) ∂city (mid m B)) ∧
      (∫ W, beamZ (mid m B) (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0) ∂city (mid m B)) *
        massIntegral (mid m B) = startup (N:=mid m B) A β t 1 := by
  intro S
  constructor
  · apply partition_positive P babyM rfl r p S
    rw [show (fun U => S (configuration _ U)) = _ from reflected_action A β]
    exact startup_ct A β _
  simpa only [one_mul,one_smul,Pi.one_def] using bare_startup P r A β
    (fun _ : Config SU.group (Domain m B) => 1)

end Paper.CutComparison
end

/-! ## The startup partition in the normalization of the exact block step -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e)
open YM.WilsonStartup YM.CF.Vale
variable {t : ℝ} (r : t ≤ 1/480) (A : RG.Clip) (β : ℝ)
open Classical
include r

theorem bare_finite {f : Config SU.group (Domain m B) → ℂ}
    (g : Measurable f) (k : ∃ C, ∀ V, ‖f V‖ ≤ C) :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    Integrable (fun W => f W.1 * beamZ (mid m B) (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0)) (city (mid m B)) := by
  intro S
  apply city_finite P babyM rfl r _ g k
  rw [show (fun U => S (configuration _ U)) = _ from reflected_action A β]
  exact startup_ct A β _

theorem bare_integral (p : 0 < t) (R : GramM (mid m B)) (L' : Loom (mid m B)) :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    (∀ᵐ W ∂city (mid m B), denZ R P L' W =
      if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0) →
    0 < partitionZ R P L' ∧ partitionZ R P L' * massIntegral (mid m B) =
      startup (N:=mid m B) A β t 1 := by
  intro S d
  have h : partitionZ R P L' =
      ∫ W, beamZ (mid m B) (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0) ∂city (mid m B) :=
    integral_congr_ae (d.mono fun _ u => congrArg (beamZ _) u)
  rw [h]
  exact bareZ (m:=m) P r A β p

theorem bare_ratio (p : 0 < t) (f : Config SU.group (Domain m B) → ℂ) :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    (∫ W, f W.1 * beamZ (mid m B) (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0) ∂city (mid m B)) /
      (∫ W, beamZ (mid m B) (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0) ∂city (mid m B)) =
      startup A β t (fun U => f (configuration _ U) • 1) /
        startup (N:=mid m B) A β t 1 := by
  intro S
  rw [← bare_startup P r A β f,← (bareZ (m:=m) P r A β p).2,
    mul_div_mul_right _ _ mass_ne]

end Paper.CutComparison
end
