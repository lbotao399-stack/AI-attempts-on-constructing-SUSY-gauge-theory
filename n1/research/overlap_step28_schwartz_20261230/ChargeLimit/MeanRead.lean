import ChargeLimit.BoundaryRead
import ChargeLimit.ReadMeasurable

/-! A sufficient normal-family condition for unseparated sectors.
It holds automatically for a finite list of sectors. Both bounds
below may depend on the single compact word. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
    {k : ℕ} {D : Data}

def Averages (P : Measure S) (T : S → QuantumTheory) (D : Data) (k : ℕ) : Prop :=
  ∀ (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    Integrable (fun s => (T s).schwinger l f) P ∧
    D.get l f = ∫ s, (T s).schwinger l f ∂P

namespace Input
variable (u : Input k)

def flow (T : S → QuantumTheory) (m : ℕ) (v : ℂ) (s : S) :=
  deform ((T s).continued u.labels) (packet u.tests) (node m) u.radius v

omit [MeasurableSpace S] in
lemma flow_grid (T : S → QuantumTheory) (m n : ℕ) :
    u.flow T m (node n) = fun s => (T s).schwinger u.labels (u.probe m n) :=
  funext fun s => (u.sample (T s) m n).symm

omit [MeasurableSpace S] in
lemma flow_last (T : S → QuantumTheory) (m : ℕ) :
    u.flow T m (endpoint (u.scale m)) = fun s => u.shiftedIntegral (T s) m := by
  funext s
  simp only [flow,deform,scale,path_end (node_pos m) u.size.nonneg,shiftedIntegral]

lemma analytic_flow (hw : ∀ᵐ s ∂P, IsWightman (T s)) (m : ℕ) :
    ∀ᵐ s ∂P, DifferentiableOn ℂ (u.flow T m · s) disk := by
  filter_upwards [hw] with s W
  exact deform_diff (W.analytic u.labels) (packet_smooth u.tests).continuous
    (packet_compact u.compact) (node_pos m) u.size

lemma measurable_flow (ha : Averages P T D k) (m n : ℕ) :
    AEStronglyMeasurable (u.flow T m (node n)) P := by
  rw [u.flow_grid]
  exact (ha _ _ (u.ordered m n)).1.aestronglyMeasurable

structure Control (P : Measure S) (T : S → QuantumTheory) : Prop where
  inside : ∀ m, Dominated P (u.flow T m)
  boundary : ∃ b : S → ℝ, Integrable b P ∧ ∀ᵐ s ∂P, ∀ m, ‖u.shiftedIntegral (T s) m‖ ≤ b s

lemma mean_cell (hw : ∀ᵐ s ∂P, IsWightman (T s)) (ha : Averages P T D k)
    (h : u.Control P T) (m : ℕ) :
    Recovers (u.grid D m) (endpoint (u.scale m)) (∫ s, u.shiftedIntegral (T s) m ∂P) := by
  have he : u.grid D m = fun n => ∫ s, u.flow T m (node n) s ∂P := by
    funext n
    rw [u.flow_grid]
    exact (ha _ _ (u.ordered m n)).2
  rw [he,← u.flow_last T m]
  exact average_read (u.analytic_flow hw m) (u.measurable_flow ha m) (h.inside m)
    (endpoint_lt (speed_pos (node_pos m) u.size.nonneg))

theorem mean_reconstruction (hw : ∀ᵐ s ∂P, IsWightman (T s)) (ha : Averages P T D k)
    (h : u.Control P T) :
    Integrable (fun s => u.moment (T s)) P ∧ u.Reconstruction D (∫ s, u.moment (T s) ∂P) := by
  have hd (m : ℕ) : AEStronglyMeasurable (fun s => u.shiftedIntegral (T s) m) P := by
    rw [← u.flow_last T m]
    apply disk_measurable (u.analytic_flow hw m) (u.measurable_flow ha m)
    rw [disk,Metric.mem_ball,dist_zero_right]
    exact endpoint_lt (speed_pos (node_pos m) u.size.nonneg)
  have hl : ∀ᵐ s ∂P, Tendsto (fun m => u.shiftedIntegral (T s) m) atTop (𝓝 (u.moment (T s))) :=
    hw.mono fun _ W => u.shifted_limit W
  obtain ⟨b,hb,hB⟩ := h.boundary
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hd hl) ?_,?_⟩
  · filter_upwards [hl,hB] with s hs hs'
    exact le_of_tendsto hs.norm (Eventually.of_forall hs')
  have he : u.interior D = fun m => ∫ s, u.shiftedIntegral (T s) m ∂P :=
    funext fun m => (u.mean_cell hw ha h m).eq
  refine ⟨fun m => by rw [he]; exact u.mean_cell hw ha h m,?_⟩
  rw [he]
  exact tendsto_integral_of_dominated_convergence b hd hb (fun m => hB.mono fun _ hs => hs m) hl

end Input
end ChargeLimit.Ordered
