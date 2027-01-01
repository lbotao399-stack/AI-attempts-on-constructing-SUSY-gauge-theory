import ChargeLimit.TraceFormula

/-! Independence of the cutoff coefficient from its auxiliary smooth extension. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

open scoped ContDiff
open Chart.Coordinates (data)
open LocalHaar (Env entry)
open Thermal.Model (Fields)
open ThermalJet (Regular Moving Expansion changeLog)
variable {P : ℝ → GaugeField N} {A : Tree.Links N}

open Asymptotic.Gaussian (matrix determinant Axis basis)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ψ : X → GaugeField N} {a : X}

lemma top_eq (K : Force.Collar c) : K.k 2 = c 1 := by
  rw [K.eq]
  simp [Force.tr]

lemma face_reading (K : Force.Collar c) :
    Tendsto (fun t => (Real.log (c 1) - Real.log (c (Tree.chart (fun _ => 1) t))) / t^2)
      (𝓝[≠] 0) (𝓝 (Tree.shift K * (3/4))) := by
  have hh := Tree.cost_face K (Tree.realize (fun _ => 1)) 0
  simp only [Tree.logFace,zero_div,zero_mul,zero_add,top_eq K,← K.eq] at hh
  have he : Tree.lengthSq (fun _ => 1) = 3 := by norm_num [Tree.lengthSq]
  rwa [he] at hh

theorem intrinsic_shift (J K : Force.Collar c) : Tree.shift J = Tree.shift K :=
  mul_right_cancel₀ (by norm_num : (3/4:ℝ) ≠ 0)
    (tendsto_nhds_unique (face_reading J) (face_reading K))

end ChargeLimit.Fluctuation
