import MeshLimit
import KernelDensity
import OrbitDominated

/-! # Two-sided comparison with physical Haar probability at every strictly coarser level -/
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

variable (H : MeshPath J q m k)

theorem mesh_path_pull (hi : i ≤ k) (g : Orbit (cell m B R.L i) → ℂ)
    (hg : Measurable g) {b : ℝ} (hb : ∀ u, ‖g u‖ ≤ b) :
    retainedRatio (H.v i) (fun u => g u • (1 : FC (Single (cell m B R.L i)))) =
    retainedRatio (H.v k) (fun u =>
      meshPull V m B H.β hi g u • (1 : FC (Single (cell m B R.L k)))) := by
  have ho := orbitMark_envelope U K.top.clip H.b (H.roof k) H.regular H.room J.hr.le
    (J.gran.trans (H.size k)) (tame_const 1)
  have ha := downMark_agrees U (mesh m R.L)
    (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j)) K.top.clip H.b H.t k
    H.v (fun j _ => meshStep_congr J q H.S H.X j (H.β j) (H.Q j)) H.bare H.recur hi
  have h0 : orbitMark U K.top.clip H.b (fun _ => 1) H.t.threshold =ᵐ[city _] H.v k :=
    ae_of_all _ fun u => (orbitMark_one U K.top.clip H.b H.t.threshold u).trans (H.bare u).symm
  exact (retainedRatio_congr ha.symm _).trans
    ((meshPull_retained J q H.S H.X H.roof H.size H.pose H.β H.Q hi _ ho g hg hb).symm.trans
      (retainedRatio_congr h0 _))

variable (hi : i < k) (f : GaugeField (cell m B R.L i*2) → ℂ)
    (hm : Measurable f) {r : ℝ} (hr : ∀ u, ‖f u‖ ≤ r)

local notation "T" => (V.L.op (k-1-i) (kint m B R.L i))
include hi hm hr

theorem mesh_path_read :
    gaugeReading (H.v i) f =
      retainedRatio (H.v (i+1)) (fun u => scalarPull T (H.β i) (f ∘ readLinks) u •
        (1 : FC (Single (cell m B R.L (i+1))))) := by
  have ht := meshKernel V m B k i (H.β i)
  have hm' := hm.comp (read_links_preserve _).measurable
  have hb' : ∀ s, ‖(f ∘ readLinks) s‖ ≤ r := fun s => hr _
  refine (orbit_scalar_eq_retained _ (f ∘ readLinks)).trans ?_
  rw [mesh_path_pull H hi.le _ hm' hb', mesh_path_pull H hi _
    (scalarPull_measurable _ _ _ ht hm') (scalarPull_le _ _ _ ht hb'), meshPull_step V m B H.β hi]

variable {b : ℝ} (hb : |H.β i * K.bind.penalty| ≤ b)
include hb

theorem mesh_haar_upper :
    ‖gaugeReading (H.v i) f‖ ≤
      Real.exp (b*2*Fintype.card (Edge (Site (More (cell m B R.L i))))) *
        ∫ U, ‖f U‖ ∂gaugeMeasure (cell m B R.L i*2) := by
  obtain ⟨hv,hp,_⟩ := mesh_path_probability H hi
  have ht := meshKernel V m B k i (H.β i)
  rw [mesh_path_read H hi f hm hr]
  exact retained_scalar_le _ _ hv hp
    (scalarPull_measurable T (H.β i) _ ht (hm.comp (read_links_preserve _).measurable))
    (scalarPull_gauge_le T (H.β i) ht f hm hr (fun u v => (mesh_density_bounds V m B k i hb u v).2))

theorem mesh_haar_lower (hn : ∀ x, 0 ≤ (f x).re) :
    Real.exp (-(b*2*Fintype.card (Edge (Site (More (cell m B R.L i)))))) *
      (∫ U, (f U).re ∂gaugeMeasure (cell m B R.L i*2)) ≤ (gaugeReading (H.v i) f).re := by
  obtain ⟨hv,hp,hz⟩ := mesh_path_probability H hi
  have ht := meshKernel V m B k i (H.β i)
  rw [mesh_path_read H hi f hm hr]
  exact retained_scalar_lower _ _ hv hp hz
    (scalarPull_measurable T (H.β i) _ ht (hm.comp (read_links_preserve _).measurable))
    (scalarPull_le T (H.β i) (f ∘ readLinks) ht (fun s => hr _))
    (scalarPull_gauge_lower T (H.β i) ht f hm hr
      (fun u v => (mesh_density_bounds V m B k i hb u v).1) hn)

end
end Paper.Occupied
