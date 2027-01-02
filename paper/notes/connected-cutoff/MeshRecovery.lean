import MeshOperator
import MeshResidual
import OrbitMoving
import ApproxLimit
import Paper.RetunedLimit

/-! # Reconstructing the ordered local-field test along the selected subsequence -/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
open YM.CF.Vale YM.CF.Vale.Grace
variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
open scoped Topology ComplexOrder

variable {J : Robes N V W} {q : Chi} {k i : ℕ}
variable {r : ℕ} (depth : ℕ → ℕ) (hd : Tendsto depth atTop atTop)
    (H : ∀ n, MeshPath J q m (depth n))
    (d : ℕ → ℝ)
    (hv : ∀ i, ∀ᶠ n in atTop, ∀ᵐ u ∂city _,
      ‖(orbitValue ((H n).v i))⁻¹ • (H n).v i u‖ ≤ d i)
    (ψ : ∀ i : ℕ, integrableOperators (cell m B R.L i) →L[ℂ] ℂ)
    (hp : ∀ i (F : Orbit (cell m B R.L i) → FC (Single (cell m B R.L i)))
      (hF : Integrable F (city _)), Tendsto (fun n => retainedRatio ((H n).v i) F)
        atTop (𝓝 (ψ i (hF.toL1 F))))
    (a : ℕ → ℝ) (Z : ℕ → Matrix Field Field ℂ)
    (l : Fin r → Field) (f : (Fin r → Space) → ℂ)

include hd hv hp

/-- Approximation can use a different level for each error tolerance.
The operators may depend on the bare cutoff, provided they converge in L¹. -/
theorem mesh_joint_limit
    (hm : ∀ ε : ℝ, 0 < ε → ∃ (i : ℕ)
      (F : ℕ → Orbit (cell m B R.L i) → FC (Single (cell m B R.L i)))
      (hF : ∀ n, Integrable (F n) (city _)) (G : Orbit (cell m B R.L i) → FC (Single (cell m B R.L i)))
      (hGI : Integrable G (city _)),
        Tendsto (fun n => (hF n).toL1 (F n)) atTop (𝓝 (hGI.toL1 G)) ∧
        ∀ᶠ n in atTop,
          orbitNorm (fun u => meshInsertion (H n) i (a n) (Z n) l f u -
            acts (F n u) ((H n).v i u)) ≤ ε * ‖orbitValue ((H n).v i)‖) :
    ∃ z : ℂ, Tendsto (fun n => latticeCorrelation (N:=cell m B R.L (depth n))
      (a n) 0 (actionCutoff (H n).t.threshold (H n).b (flowAction K.top.clip))
        (Z n) l f) atTop (𝓝 z) := by
  refine approx_limit _ fun ε he => ?_
  obtain ⟨i,F,hF,G,hGI,hG,hr⟩ := hm ε he
  have hi := hd.eventually (eventually_ge_atTop i)
  refine ⟨fun n => retainedRatio ((H n).v i) (F n), ψ i (hGI.toL1 G),?_,?_⟩
  · refine orbit_operator_varying (fun n => (H n).v i) (ψ i) (b:=d i)
      ?_ (hp i) F hF G hGI hG
    filter_upwards [hi,hv i] with n h1 h2
    exact ⟨(mesh_path_probability (H n) h1).1.aestronglyMeasurable,h2⟩
  · filter_upwards [hi,hr] with n hn h
    exact (mesh_joint_error (H n) hn (a n) (Z n) l f (hF n)).trans
      ((div_le_iff₀ (norm_pos_iff.mpr (mesh_path_probability (H n) hn).2.2)).mpr h)

end
end Paper.Occupied
