import NativeRows
import SeaIntegral

/-! # Sharp bare vector with the actual gauge and fermion factors

The right hand side of bareDensity in Paper.Flow is expanded here with
Grasp, clip, cutoff and coupling as separate parameters. The reading is
formed before integration and before the vacuum quotient. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {N a B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ t : ℝ}

theorem coordinates_smul (c d : Site N) (z : ℂ) (x : Wave (Single N)) :
    coordinates c d (z • x) = z • coordinates c d x := by
  simp only [coordinates,returnWave,unseam,map_smul]

theorem mask_guard (U : GaugeField (N*2)) (ht : 0 < t) (hd : 2*t ≤ δ)
    (h : U ∈ collar N t) : Guard (fun i => toE (U i)) δ := by
  apply guard_of (by linarith : 0 < δ) U
  intro x i j hij
  have he : size (plaquette U x i j) ≤ t := by
    rcases lt_or_gt_of_ne hij with hi|hj
    · exact h (x,i,j) hi
    rw [plaquette_flip,size_inv]
    exact h (x,j,i) hj
  exact he.trans (by linarith)

variable (P : Grasp Y B δ) (clip : RG.Clip) (b : ℝ)

open Classical in
def bareVector (t : ℝ) (V : Skin a B) : Wave (Single (CSide a B)) :=
  if ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ t then
    Complex.exp (-((b * bareGauge clip V : ℝ) : ℂ)) • changeM P V firstM else 0

def bareReading (t : ℝ) (O : GaugeField (Domain a B) → Grassmann (CSide a B))
    (U : GaugeField (Domain a B)) : ℂ :=
  inner ℂ (coordinates (northZ a B) (opposite _) (mateK (CSide a B)))
    (acts (rawSource (physicalJ (CSide a B)) (physicalJ_skew _) (O U))
      (coordinates (northZ a B) (opposite _) (bareVector P clip b t (portLinks U))))

variable (k : P.roundZ ≤ (CSide a B).val)
include k

set_option maxHeartbeats 800000 in
theorem bare_eq_guarded
    (hg : ∀ U : GaugeField (Domain a B),
      (∀ p, SU.group.chord (YM.Lattice.faceValue (portLinks U) p) ≤ t) →
        Guard (fun i => toE (U i)) δ)
    (O : GaugeField (Domain a B) → Grassmann (CSide a B))
    (U : GaugeField (Domain a B)) :
    bareReading P clip b t O U = seaDensity 0 (actionCutoff t b (flowAction clip)) O U := by
  classical
  rw [bareReading,bareVector,seaDensity,bare_weight]
  by_cases h : ∀ p, SU.group.chord (YM.Lattice.faceValue (portLinks U) p) ≤ t
  · have g := hg U h
    rw [if_pos h,if_pos h,coordinates_smul,map_smul,inner_smul_right,
      coordinates_ref,Complex.ofReal_exp,Complex.ofReal_neg]
    have eq : coordinates (northZ a B) (opposite (CSide a B))
        (changeM P (portLinks U) firstM) =
        filled (physicalP (opposite (CSide a B)) (fermionLinks U)) (physicalJ (CSide a B)) :=
      coordinates_changeM P U k g _
    rw [eq,amplitude]
  · rw [if_neg h,if_neg h]
    simp [coordinates,returnWave,unseam]

variable (ht : 0 < t) (hd : 2*t ≤ δ)
include ht hd

theorem bare_eq (O : GaugeField (Domain a B) → Grassmann (CSide a B))
    (U : GaugeField (Domain a B)) :
    bareReading P clip b t O U = seaDensity 0 (actionCutoff t b (flowAction clip)) O U := by
  exact bare_eq_guarded P clip b k (fun V h =>
    mask_guard (N:=CSide a B) V ht hd ((faceMask_iff V t).mp h)) O U

theorem bare_integral (O : GaugeField (Domain a B) → Grassmann (CSide a B)) :
    (∫ U, bareReading P clip b t O U ∂gaugeMeasure (Domain a B)) =
      latticeIntegral 0 (actionCutoff t b (flowAction clip)) O / massIntegral (CSide a B) := by
  rw [funext (bare_eq P clip b k ht hd O)]
  apply sea_integral
  intro U h
  apply collar_regular (by linarith [P.baseY.2.1] : t ≤ 1/2000)
  apply (faceMask_iff U t).mp
  by_contra e
  exact h (by rw [bare_weight,if_neg e])

theorem bare_finite {O : GaugeField (Domain a B) → Grassmann (CSide a B)} (hO : Tame O) :
    Integrable (bareReading P clip b t O) (gaugeMeasure (Domain a B)) ∧
    (∫ U, bareReading (a:=a) P clip b t (fun _ => 1) U ∂gaugeMeasure (Domain a B)) ≠ 0 := by
  rw [funext (bare_eq P clip b k ht hd O),funext (bare_eq P clip b k ht hd (fun _ => 1))]
  exact sea_sharp clip b ht (by linarith [P.baseY.2.1]) hO

theorem bare_expectation (O : GaugeField (Domain a B) → Grassmann (CSide a B)) :
    (∫ U, bareReading P clip b t O U ∂gaugeMeasure (Domain a B)) /
      (∫ U, bareReading (a:=a) P clip b t (fun _ => 1) U ∂gaugeMeasure (Domain a B)) =
      expectation 0 (actionCutoff t b (flowAction clip)) O := by
  rw [bare_integral P clip b k ht hd,bare_integral P clip b k ht hd,
    div_div_div_cancel_right₀ mass_ne]
  rfl

/-- The sharp action at the native initial scale, for the full ordered
product with arbitrary mixing and an arbitrary joint position test. -/
theorem bare_correlation (s : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) {r : ℕ}
    (l : Fin r → Paper.Field) (f : (Fin r → Space) → ℂ) :
    (∑ x : Fin r → Paper.Lattice (CSide a B),
      (s:ℂ)^(4*r) * f (fun j => position s (x j)) *
      ((∫ U, bareReading P clip b t (column x l Z) U ∂gaugeMeasure (Domain a B)) /
       (∫ U, bareReading (a:=a) P clip b t (fun _ => 1) U ∂gaugeMeasure (Domain a B)))) =
    latticeCorrelation (N:=CSide a B) s 0 (actionCutoff t b (flowAction clip)) Z l f := by
  unfold latticeCorrelation
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [bare_expectation P clip b k ht hd]
  rfl

end
end Paper.Occupied
