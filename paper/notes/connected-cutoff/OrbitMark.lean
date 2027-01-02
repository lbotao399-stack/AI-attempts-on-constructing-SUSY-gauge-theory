import ScalarStep
import MarkedKet

/-! # Initial marked vectors in the orbit measure of the block step -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {N a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ t : ℝ}

def readLinks (u : Orbit N) : GaugeField (N*2) := fun e => ofE (u.1 e)

theorem read_links_preserve (N : Side) :
    MeasurePreserving (readLinks (N:=N)) (integrationLaw N) (gaugeMeasure (N*2)) := by
  have hc : Continuous ofE := Continuous.subtype_mk fund_cont _
  have hp : MeasurePreserving ofE SU.group.probHaar haar :=
    MonoidHom.measurePreserving (f:=ofE) (μ:=SU.group.probHaar)
      (ν:=haar) hc (fun x => ⟨toE x,rfl⟩) (by simp)
  have h : MeasurePreserving (fun u : Pane N => fun i => ofE (u i))
      (prior SU.group (More N)) (gaugeMeasure (N*2)) :=
    measurePreserving_pi (fun _ : Paper.Lattice (N*2) × Fin 4 => SU.group.probHaar)
      (fun _ => haar) (f:=fun _ => ofE) (fun _ => hp)
  have e : MeasurePreserving Prod.fst (integrationLaw N) (prior SU.group (More N)) :=
    ⟨measurable_fst,by rw [integrationLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩
  exact h.comp e

variable (P : Grasp Y B δ) (clip : RG.Clip) (b₀ : ℝ)
variable (O : GaugeField (Domain b B) → Grassmann (CSide b B))

def orbitMark (t : ℝ) (u : Orbit (CSide b B)) :=
  initialMark P clip b₀ t O (readLinks u)

theorem orbit_integral (k : P.roundZ ≤ (CSide b B).val) (ht : 0 < t)
    (hd : 2*t ≤ δ) (hO : Tame O) :
    Integrable (fun u => contraction (CSide b B) (orbitMark P clip b₀ O t u))
      (integrationLaw (CSide b B)) ∧
    (∫ u, contraction (CSide b B) (orbitMark P clip b₀ O t u)
      ∂integrationLaw (CSide b B)) =
      latticeIntegral 0 (actionCutoff t b₀ (flowAction clip)) O / massIntegral (CSide b B) := by
  have hm := read_links_preserve (CSide b B)
  have hi := (bare_finite P clip b₀ k ht hd hO).1
  have e (u : Orbit (CSide b B)) :
      contraction (CSide b B) (orbitMark P clip b₀ O t u) =
        bareReading P clip b₀ t O (readLinks u) := initial_mark_inner P clip b₀ t O _
  simp_rw [e]
  refine ⟨(hm.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rw [← bare_integral P clip b₀ k ht hd O,← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (bareReading P clip b₀ t O) _ from
      by rw [hm.map_eq]; exact hi.aestronglyMeasurable)).symm

/-- One contracted block step, starting at the actual ordered source.
All integration variables on the left use the block map's orbit law. -/
theorem first_marked_step (G : Ratio (CSide a B) (CSide b B))
    (T : RG.StepData (More (CSide a B)) (More (CSide b B))) (β : ℝ)
    (M : Tulip.Male) (Q : Op Slot) {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → Orbit (CSide a B) → Orbit (CSide b B) → nomA a b B)
    (h : G.count = L) (k : P.roundZ ≤ (CSide a B).val)
    (g : ∀ i s u, JointB G (X i s u) δ) (hp : T.IsKernel β SU.group)
    (ht : 0 < t) (hd : 2*t ≤ δ) (hO : Tame O) :
    (∫ s, (∫ u, contraction (CSide a B)
        (transfer G T β M Q X (orbitMark P clip b₀ O t) j s u)
        ∂integrationLaw (CSide b B)) ∂integrationLaw (CSide a B)) =
      latticeIntegral 0 (actionCutoff t b₀ (flowAction clip)) O / massIntegral (CSide b B) := by
  obtain ⟨hv,he⟩ := orbit_integral P clip b₀ O (P.clock_fine G k) ht hd hO
  exact (contracted_integral P G T β M Q X _ h k g (by linarith) hp hv).trans he

end
end Paper.Occupied
