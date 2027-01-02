import OrbitDivision
import MeshPath

/-! # One compensated vacuum for every retained scale of a fixed period -/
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

theorem mesh_same_partition (H : MeshPath J q m k) (hi : i ≤ k) :
    orbitValue (H.v i) = orbitValue (H.v 0) := by
  have he (j : ℕ) (hj : j ≤ k) := (mesh_positive J q H.S H.X H.roof H.size H.pose H.Q
    H.β H.b H.t H.regular H.room H.v H.bare H.recur hj).2.1
  exact (he i hi).trans (he 0 (Nat.zero_le _)).symm

theorem mesh_compensated_limit (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Tendsto depth atTop atTop) (H : ∀ p n, MeshPath J q (period p) (depth n))
    (c : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℝ)
    (hb : ∀ p i, ∀ᶠ n in atTop, ∀ᵐ u ∂city _, ‖c p n • (H p n).v i u‖ ≤ b p i) :
    ∃ (ψ : ∀ p i : ℕ, integrableOperators (cell (period p) B R.L i) →L[ℂ] ℂ)
      (z : ℕ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ p i,
      ‖ψ p i‖ ≤ b p i ∧ ψ p i (retainedUnit _) = z p ∧
      Tendsto (fun n => c p (φ n) * orbitValue ((H p (φ n)).v i)) atTop (𝓝 (z p)) ∧
      (∀ (F : Orbit (cell (period p) B R.L i) → FC (Single (cell (period p) B R.L i)))
          (hF : Integrable F (city _)),
        Tendsto (fun n => c p (φ n) *
          orbitValue (fun u => acts (F u) ((H p (φ n)).v i u))) atTop
          (𝓝 (ψ p i (hF.toL1 F)))) ∧
      (z p ≠ 0 →
        (∀ᶠ n in atTop, ∀ᵐ u ∂city _,
          ‖(orbitValue ((H p (φ n)).v i))⁻¹ • (H p (φ n)).v i u‖ ≤ 2 * b p i / ‖z p‖) ∧
        ∀ (F : Orbit (cell (period p) B R.L i) → FC (Single (cell (period p) B R.L i)))
          (hF : Integrable F (city _)),
          Tendsto (fun n => retainedRatio ((H p (φ n)).v i) F) atTop
            (𝓝 (ψ p i (hF.toL1 F) / z p))) := by
  have hmeas (p i : ℕ) : ∀ᶠ n in atTop, AEStronglyMeasurable ((H p n).v i) (city _) ∧
      ∀ᵐ u ∂city _, ‖c p n • (H p n).v i u‖ ≤ b p i := by
    filter_upwards [hd.eventually (eventually_ge_atTop i),hb p i] with n hn h
    exact ⟨(mesh_path_probability (H p n) hn).1.aestronglyMeasurable,h⟩
  obtain ⟨ψ,φ,hφ,hψ⟩ := compensated_subsequence
    (fun j : ℕ × ℕ => cell (period j.1) B R.L j.2) (fun j n => (H j.1 n).v j.2)
    (fun j n => c j.1 n) (fun j => b j.1 j.2) (fun j => hmeas j.1 j.2)
  refine ⟨fun p i => ψ (p,i),fun p => ψ (p,0) (retainedUnit _),φ,hφ,fun p i => ?_⟩
  have h0 := compensated_vacuum (hψ (p,0)).2
  have hi := compensated_vacuum (hψ (p,i)).2
  have he : ψ (p,i) (retainedUnit _) = ψ (p,0) (retainedUnit _) := by
    apply tendsto_nhds_unique hi
    refine h0.congr' ?_
    filter_upwards [(hd.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop i)] with n hn
    exact congrArg (c p (φ n) * ·) (mesh_same_partition (H p (φ n)) hn).symm
  rw [he] at hi
  refine ⟨(hψ (p,i)).1,he,hi,(hψ (p,i)).2,fun hz => ⟨?_,?_⟩⟩
  · exact compensated_vector_bound hz hi (hφ.tendsto_atTop.eventually (hb p i))
  · intro F hF
    have h := compensated_normalize (hψ (p,i)).2 (ne_of_eq_of_ne he hz) F hF
    rw [he] at h
    exact h

end
end Paper.Occupied
