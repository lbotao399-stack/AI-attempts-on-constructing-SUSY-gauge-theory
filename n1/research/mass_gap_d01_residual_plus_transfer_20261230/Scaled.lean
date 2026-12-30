import MassLift.Units
import MassLift.Joint

/-! Common dimension-three coefficients up to a regulator-dependent real unit. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IterLim)
variable {E : FieldNodes.Euclid P} {u : ℕ → ℕ → ℝ}

def ScaledTop (X : Auxiliary P) (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V : Third,
    leading P.R i N V = (u i N : ℂ) • leading (atZero X) i N V

theorem scaled_of_lower (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V : Third,
    P.R.ren i N V.val [] - (u i N : ℂ) • X.R0.ren i N V.val [] ∈ polyDim 5) :
    ScaledTop X u := by
  filter_upwards [h] with i a
  filter_upwards [a] with N b
  intro V
  refine Subtype.ext (Subtype.ext ?_)
  change classicalZero.mkQ (P.R.ren i N V.val []) =
    (u i N : ℂ) • classicalZero.mkQ (X.R0.ren i N V.val [])
  rw [sub_eq_zero.1 (low_zero le_rfl (b V)),map_smul]

theorem scaled_two_slots (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V : Third,
    P.R.ren i N V.val [] - ((1 - P.tr.m i N)⁻¹ : ℝ) • X.R0.ren i N V.val [] ∈ polyDim 5) :
    ScaledTop X (twoSlots P.tr) := by
  apply scaled_of_lower
  filter_upwards [h] with i a
  filter_upwards [a,twoSlots_eventually P.tr i] with N b e
  intro V
  rw [e,Complex.coe_smul]
  exact b V

def Unity (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, Tendsto (fun N => (u i N : ℂ)) atTop (𝓝 1)

theorem twoSlots_unity (tr : Trajectory) : Unity (twoSlots tr) :=
  Eventually.of_forall (twoSlots_lim tr)

def selectedUnit (s : Selection P.R) (u : ℕ → ℕ → ℝ) (t : Indices) : ℂ :=
  u (s.p t.1) (s.c t.2)

theorem Unity.selected (hu : Unity u) (s : Selection P.R) :
    ∀ᶠ i in atTop, Tendsto (fun N => selectedUnit s u (i,N)) atTop (𝓝 1) :=
  (s.hp.tendsto_atTop.eventually hu).mono fun _ hi => hi.comp s.hc.tendsto_atTop

/-- A solution in the positive system gives one in the zero system by
multiplication, without dividing by a small singular value. -/
theorem ScaledTop.transfer (h : ScaledTop X u) (s : Selection P.R) :
    ∀ᶠ t in stages, ∀ x : Coords,
      table (atZero X) s.p s.c t (chart (selectedUnit s u t • x)) =
      table P.R s.p s.c t (chart x) := by
  have he : ∀ᶠ t in stages, ∀ V : Third, table P.R s.p s.c t V =
      selectedUnit s u t • table (atZero X) s.p s.c t V :=
    (s.hp.tendsto_atTop.eventually h).mono fun _ hi => s.hc.tendsto_atTop.eventually hi
  filter_upwards [he] with t ht
  intro x
  rw [map_smul,map_smul,ht]

theorem ScaledTop.close (h : ScaledTop X u) (hu : Unity u)
    (fr : FieldNodes.FreeLimit P E) (c : OneMap.CarriesPlus X) : CloseSolutions X := by
  obtain ⟨z,-,sol⟩ := positive_solution fr c
  intro s
  let x := running P.R X s.p s.c
  have hx : Tendsto x stages (𝓝 (chart.symm (z • plusName))) := (sol s).2
  have hv : Tendsto (selectedUnit s u) stages (𝓝 1) :=
    Filter.Tendsto.curry (f := fun i N => selectedUnit s u (i,N)) (hu.selected s)
  have hp : Tendsto (fun t => selectedUnit s u t • x t) stages
      (𝓝 (chart.symm (z • plusName))) := by simpa only [one_smul] using hv.smul hx
  obtain ⟨B,hB⟩ := bounded_coords hp
  refine ⟨fun t => selectedUnit s u t • x t,x,B,?_,?_⟩
  · filter_upwards [hB,(sol s).1,h.transfer s] with t hb he ht
    exact ⟨hb,(ht (x t)).trans he.2,he.2⟩
  · simpa only [sub_self] using hp.sub hx

#print axioms MassLift.ScaledTop
#print axioms MassLift.scaled_of_lower
#print axioms MassLift.scaled_two_slots
#print axioms MassLift.Unity
#print axioms MassLift.twoSlots_unity
#print axioms MassLift.selectedUnit
#print axioms MassLift.Unity.selected
#print axioms MassLift.ScaledTop.transfer
#print axioms MassLift.ScaledTop.close

end MassLift
end
