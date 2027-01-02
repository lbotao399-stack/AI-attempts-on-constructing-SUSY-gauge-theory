import MeshMeasure

/-! # Pullbacks of bounded measurable functions and equivalence of the retained limit to Haar -/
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

def meshTest (H : MeshPath J q m k) (hi : i < k)
    (f : GaugeField (cell m B R.L i*2) → ℂ) (x : GaugeField (cell m B R.L k*2)) :=
  meshPull V m B H.β hi.le (f ∘ readLinks)
    (portLinks x,Classical.arbitrary (Ids (cell m B R.L k)))

def meshReading (H : MeshPath J q m k) (i : ℕ)
    (f : GaugeField (cell m B R.L i*2) → ℂ) :=
  if hi : i < k then
    expectation 0 (actionCutoff H.t.threshold H.b (flowAction K.top.clip))
      (fun x => meshTest H hi f x • (1 : Grassmann (cell m B R.L k)))
  else 0

theorem meshReading_eq (H : MeshPath J q m k) (hi : i < k)
    (f : GaugeField (cell m B R.L i*2) → ℂ) (hf : Measurable f)
    {r : ℝ} (hr : ∀ u, ‖f u‖ ≤ r) :
    meshReading H i f = gaugeReading (H.v i) f := by
  have hm := hf.comp (read_links_preserve _).measurable
  have hb : ∀ u, ‖(f ∘ readLinks) u‖ ≤ r := fun u => hr _
  have h0 : orbitMark U K.top.clip H.b (fun _ => 1) H.t.threshold =ᵐ[city _] H.v k :=
    ae_of_all _ fun u => (orbitMark_one U K.top.clip H.b H.t.threshold u).trans (H.bare u).symm
  have hg : Measurable (meshTest H hi f) :=
    (meshPull_measurable V m B H.β hi.le _ hm).comp
      ((portLinks_preserve _).measurable.prodMk measurable_const)
  have hh : ∀ x, ‖meshTest H hi f x‖ ≤ r := fun x =>
    meshPull_le V m B H.β hi.le _ hb (portLinks x,Classical.arbitrary (Ids _))
  have e (u : Orbit (cell m B R.L k)) :
      meshTest H hi f (readLinks u) = meshPull V m B H.β hi.le (f ∘ readLinks) u :=
    meshPull_gauge V m B H.β hi _ rfl
  rw [meshReading,dif_pos hi,← initial_scalar_read U (mesh m R.L k) K.top.clip H.b
    (meshTest H hi f) H.t (H.roof k) H.regular H.room J.hr.le (J.gran.trans (H.size k))
    hg ⟨r,hh⟩]
  simp_rw [e]
  exact (retainedRatio_congr h0 _).trans
    ((mesh_path_pull H hi.le _ hm hb).symm.trans (orbit_scalar_eq_retained _ _).symm)

theorem mesh_limit_event (depth : ℕ → ℕ) (hd : Tendsto depth atTop atTop)
    (H : ∀ n, MeshPath J q m (depth n))
    {b : ℝ} (hb : ∀ᶠ n in atTop, |(H n).β i * K.bind.penalty| ≤ b)
    (μ : Measure (GaugeField (cell m B R.L i*2))) [IsProbabilityMeasure μ]
    (hl : ∀ f : GaugeField (cell m B R.L i*2) → ℂ, Measurable f → ∀ r : ℝ,
      (∀ u, ‖f u‖ ≤ r) → Tendsto (fun n => gaugeReading ((H n).v i) f)
      atTop (𝓝 (∫ U, f U ∂μ)))
    {A : Set (GaugeField (cell m B R.L i*2))} (ha : MeasurableSet A) :
    Real.exp (-(b*2*Fintype.card (Edge (Site (More (cell m B R.L i)))))) *
        (gaugeMeasure _).real A ≤ μ.real A ∧
    μ.real A ≤ Real.exp (b*2*Fintype.card (Edge (Site (More (cell m B R.L i))))) *
        (gaugeMeasure _).real A := by
  let f := A.indicator (fun _ => (1 : ℂ))
  have hf : Measurable f := measurable_const.indicator ha
  have hr : ∀ u, ‖f u‖ ≤ 1 := by
    intro u
    by_cases h : u ∈ A <;> simp [f,h]
  have hn : ∀ u, 0 ≤ (f u).re := by
    intro u
    by_cases h : u ∈ A <;> simp [f,h]
  have h := mesh_limit_haar depth hd H hb f hf hr hn (hl f hf 1 hr)
  have e₁ (u) : (f u).re = A.indicator (fun _ => (1 : ℝ)) u := by
    by_cases h : u ∈ A <;> simp [f,h]
  have e₂ (u) : ‖f u‖ = A.indicator (fun _ => (1 : ℝ)) u := by
    by_cases h : u ∈ A <;> simp [f,h]
  simp_rw [e₁,e₂] at h
  simpa only [f,integral_indicator_const _ ha,smul_eq_mul,Complex.real_smul,mul_one,
    Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg] using h

end
end Paper.Occupied
