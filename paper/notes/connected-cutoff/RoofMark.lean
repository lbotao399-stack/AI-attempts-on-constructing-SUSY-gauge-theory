import OrbitMark
import YM.CF.Skye.Pine
import YM.RG.Masks

/-! # Use the native smoothing map on the support of the initial law

The small-plaquette threshold need only lie below the threshold at
which the smoothing map changes a link. No factor of two is needed. -/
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
variable {N b B L : Side} {j r : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ d e : ℝ}
variable {q : RG.BudgetPoint}

theorem roof_guard {A : Orbit N → Pane N} (hr : Roof N d e r A)
    (ht : q.threshold ≤ d) (he : e ≤ δ) (V : Pane N)
    (hV : ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ q.threshold) :
    Guard V δ := by
  have hf : RG.flags d V = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨p,_,hp⟩ := (RG.flags_spec ..).mp hi
    exact (not_lt_of_ge ((hV p).trans ht)) hp
  let τ : Ids N := Classical.arbitrary _
  have ha : A (V,τ) = V := funext fun i => hr.lamp V τ i (by simp [hf])
  have g := (hr.paid (V,τ)).shrink he
  rwa [ha] at g

variable (P : Grasp Y B δ) (clip : RG.Clip) (β : ℝ)
variable {A : Orbit (CSide b B) → Pane (CSide b B)}
variable (hr : Roof (CSide b B) d e r A) (ht : q.threshold ≤ d) (hu : d ≤ e) (he : e ≤ δ)
variable (k : P.roundZ ≤ (CSide b B).val)

include k hr ht he in
theorem roof_reading (O : GaugeField (Domain b B) → Grassmann (CSide b B))
    (u : Orbit (CSide b B)) :
    contraction (CSide b B) (orbitMark P clip β O q.threshold u) =
      seaDensity 0 (actionCutoff q.threshold β (flowAction clip)) O (readLinks u) :=
  (initial_mark_inner P clip β q.threshold O _).trans
    (bare_eq_guarded P clip β k (fun U h => roof_guard hr ht he (portLinks U) h) O _)

include k hr ht hu he in
theorem roof_integral {O : GaugeField (Domain b B) → Grassmann (CSide b B)} (hO : Tame O) :
    Integrable (fun u => contraction (CSide b B) (orbitMark P clip β O q.threshold u))
      (integrationLaw (CSide b B)) ∧
    (∫ u, contraction (CSide b B) (orbitMark P clip β O q.threshold u)
      ∂integrationLaw (CSide b B)) =
      latticeIntegral 0 (actionCutoff q.threshold β (flowAction clip)) O /
        massIntegral (CSide b B) := by
  have hs : q.threshold ≤ 1/2000 :=
    ((ht.trans hu).trans he).trans (by linarith only [P.baseY.2.1])
  have hm := read_links_preserve (CSide b B)
  have hi := (sea_sharp clip β q.threshold_pos hs hO).1
  simp_rw [roof_reading P clip β hr ht he k O]
  refine ⟨(hm.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  have reg : ∀ U : GaugeField (Domain b B),
      wilsonWeight 0 (actionCutoff q.threshold β (flowAction clip)) U ≠ 0 →
      Regular (fermionLinks U) := by
    intro U hU
    apply collar_regular hs
    apply (faceMask_iff U q.threshold).mp
    by_contra hn
    exact hU (by rw [bare_weight,if_neg hn])
  rw [← sea_integral reg O,← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (seaDensity 0
      (actionCutoff q.threshold β (flowAction clip)) O) _ from
      by rw [hm.map_eq]; exact hi.aestronglyMeasurable)).symm

end
end Paper.Occupied
