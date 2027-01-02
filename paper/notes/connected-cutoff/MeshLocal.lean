import MeshVacuum
import MeshPerSite
import MeshRecovery

/-! # A single cutoff subsequence before division by the compensated partition -/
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
variable {r : ℕ}

/-- Absolute error on a compensated numerator. The same level-zero
factor works for all retained levels. -/
theorem mesh_compensated_error (H : MeshPath J q m k) (hi : i ≤ k)
    (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin r → Field) (f : (Fin r → Space) → ℂ)
    {F : Orbit (cell m B R.L i) → FC (Single (cell m B R.L i))}
    (hF : Integrable F (city _)) (c : ℂ) :
    ‖c * orbitValue (H.v 0) * latticeCorrelation (N:=cell m B R.L k) a 0
        (actionCutoff H.t.threshold H.b (flowAction K.top.clip)) Z l f -
      c * orbitValue (fun u => acts (F u) (H.v i u))‖ ≤
    ‖c‖ * orbitNorm (fun u => meshInsertion H i a Z l f u - acts (F u) (H.v i u)) := by
  have hn := (mesh_path_probability H hi).2.2
  have he := (le_div_iff₀ (norm_pos_iff.mpr hn)).mp (mesh_joint_error H hi a Z l f hF)
  rw [← norm_mul,sub_mul,retainedRatio,div_mul_cancel₀ _ hn,mul_comm _ (orbitValue (H.v i))]
    at he
  rw [← mesh_same_partition H hi,mul_assoc,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

variable {x h : ℝ} {c : ℝ → ℝ} {n₀ : ℕ}

/-- The test family and the field-mixing matrices are quantified after
the subsequence. The remaining input is a source estimate in absolute
units, without a bound on a ratio or a limiting partition. -/
theorem mesh_local_subsequence (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Tendsto depth atTop atTop) (H : ∀ p n, MeshPath J q (period p) (depth n))
    (G : ∀ p, ℕ → ∀ i, GramM (cell (period p) B R.L i))
    (D : ∀ p n, MeshCosts (H p n) (G p n) x h c n₀) :
    let u := fun p n => Complex.exp (-(G p n 0).v)
    let Z₀ := fun p n => u p n * orbitValue ((H p n).v 0)
    ∃ (z : ℕ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ p,
      Tendsto (fun n => Z₀ p (φ n)) atTop (𝓝 (z p)) ∧
      ∀ (r : ℕ) (a : ℕ → ℝ) (Z : ℕ → Matrix Field Field ℂ)
        (l : Fin r → Field) (f : (Fin r → Space) → ℂ),
      let X := fun n => latticeCorrelation (N:=cell (period p) B R.L (depth n)) (a n) 0
        (actionCutoff (H p n).t.threshold (H p n).b (flowAction K.top.clip)) (Z n) l f
      (∀ ε : ℝ, 0 < ε → ∃ (i : ℕ)
        (F : Orbit (cell (period p) B R.L i) → FC (Single (cell (period p) B R.L i))),
        Integrable F (city _) ∧ ∀ᶠ n in atTop,
          ‖u p n‖ * orbitNorm (fun y => meshInsertion (H p n) i (a n) (Z n) l f y -
            acts (F y) ((H p n).v i y)) ≤ ε) →
      ∃ w : ℂ, Tendsto (fun n => Z₀ p (φ n) * X (φ n)) atTop (𝓝 w) ∧
        (z p ≠ 0 → Tendsto (fun n => X (φ n)) atTop (𝓝 (w / z p))) := by
  intro u Z₀
  obtain ⟨ψ,z,φ,hφ,hψ⟩ := mesh_compensated_limit period depth hd H u
    (fun p i => meshBound V W.C (period p) B x c i) (mesh_uniform_bound period depth hd H G D)
  refine ⟨z,φ,hφ,fun p => ?_⟩
  have h0 : Tendsto (fun n => Z₀ p (φ n)) atTop (𝓝 (z p)) := (hψ p 0).2.2.1
  refine ⟨h0,?_⟩
  intro r a Z l f X hm
  have he : ∃ w : ℂ, Tendsto (fun n => Z₀ p (φ n) * X (φ n)) atTop (𝓝 w) := by
    apply approx_limit
    intro ε hε
    obtain ⟨i,F,hF,hE⟩ := hm ε hε
    refine ⟨_,_,(hψ p i).2.2.2.1 F hF,?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (hd.eventually (eventually_ge_atTop i)),
      hφ.tendsto_atTop.eventually hE] with n hn h
    exact (mesh_compensated_error (H p (φ n)) hn (a _) (Z _) l f hF (u p (φ n))).trans h
  obtain ⟨w,hw⟩ := he
  refine ⟨w,hw,fun hz => (hw.div h0 hz).congr' ?_⟩
  filter_upwards [h0.eventually_ne hz] with n hn
  exact mul_div_cancel_left₀ _ hn

end
end Paper.Occupied
