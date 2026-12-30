import MassLift.Solution
import MassLift.Transfer

/-! The two ensembles only have to match one controlled direction. -/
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
variable {E : FieldNodes.Euclid P}

/-- One bounded preimage of the target at both masses.
The coefficient maps may differ in every other direction. -/
def Meeting (X : Auxiliary P) : Prop :=
  ∀ s : Selection P.R, ∃ (x : Indices → Coords) (B : ℝ), ∀ᶠ t in stages,
    ‖x t‖ ≤ B ∧ table P.R s.p s.c t (chart (x t)) = desired X s.p s.c t ∧
    table (atZero X) s.p s.c t (chart (x t)) = desired X s.p s.c t

theorem bounded_coords {x : Indices → Coords} {y : Coords}
    (h : Tendsto x stages (𝓝 y)) : ∃ B : ℝ, ∀ᶠ t in stages, ‖x t‖ ≤ B :=
  ⟨‖y‖ + 1, (h.norm.eventually (eventually_lt_nhds
    (by linarith : ‖y‖ < ‖y‖ + 1))).mono fun _ hi => hi.le⟩

theorem same_meeting (fr : FieldNodes.FreeLimit P E) (h : OneMap.CarriesPlus X)
    (same : SameTop X) : Meeting X := by
  obtain ⟨z, -, sol⟩ := positive_solution fr h
  intro s
  obtain ⟨B,hB⟩ := bounded_coords (sol s).2
  have he : ∀ᶠ t in stages, table P.R s.p s.c t = table (atZero X) s.p s.c t :=
    (s.hp.tendsto_atTop.eventually same).mono fun _ hi => s.hc.tendsto_atTop.eventually hi
  refine ⟨running P.R X s.p s.c, B, ?_⟩
  filter_upwards [hB, (sol s).1, he] with t hb ht h0
  exact ⟨hb, ht.2, by rw [← h0]; exact ht.2⟩

def change (X : Auxiliary P) (f : Test) (w : Word) (i N : ℕ) : Third →ₗ[ℂ] ℂ :=
  (front (atZero X) i N f w - front P.R i N f w) ∘ₗ (Label.dim 6).subtype

theorem change_apply (X : Auxiliary P) (f : Test) (w : Word) (i N : ℕ) (V : Third) :
    change X f w i N V =
      corr0 X i N ((V.val,f) :: w) - corrA P.R i N ((V.val,f) :: w) := by
  rw [change, LinearMap.comp_apply, LinearMap.sub_apply, front_apply, front_apply]
  rfl

theorem change_target (X : Auxiliary P) (f : Test) (w : Word) (i N : ℕ) (V : Third)
    (ha : leading P.R i N V = goal X i N) (hz : leading (atZero X) i N V = goal X i N) :
    change X f w i N V = insert0 X f w i N - insertA X f w i N := by
  rw [change, LinearMap.comp_apply, LinearMap.sub_apply, Submodule.subtype_apply,
    front_goal _ _ _ _ hz, front_goal _ _ _ _ ha, targetA, target0]
  rfl

theorem Aligned.selected_insert (a : Aligned X D) (m : Meeting X) (s : Selection P.R)
    (f : Test) (w : Word) (h : SepA (f :: tests w)) :
    Vanish fun i N => insert0 X f w (s.p i) (s.c N) - insertA X f w (s.p i) (s.c N) := by
  obtain ⟨x,B,hx⟩ := m s
  let F (t : Indices) := change X f w (s.p t.1) (s.c t.2)
  have hv : ∀ V, Vanish fun i N => F (i,N) V := by
    intro V
    simp only [F, change_apply]
    exact (a.late (l := (V.val,f) :: w) h).select s.hp s.hc
  refine (fixed_read basis (x := x) (B := B) (hx.mono fun _ hh => hh.1) F hv).congr ?_
  exact (at_each (Q := fun i N =>
    F (i,N) (chart (x (i,N))) = insert0 X f w (s.p i) (s.c N) -
      insertA X f w (s.p i) (s.c N))).mp
    (hx.mono fun t ht => change_target X f w _ _ _ ht.2.1 ht.2.2)

theorem Aligned.selected_plus (a : Aligned X D) (m : Meeting X) (s : Selection P.R)
    (V : Label) (hV : PlusInA X s V) (f : Test) (w : Word) (h : SepA (f :: tests w)) :
    IterLim (fun i N => insert0 X f w (s.p i) (s.c N) -
      corr0 X (s.p i) (s.c N) ((V,f) :: w)) 0 := by
  have b := (a.late (l := (V,f) :: w) h).select s.hp s.hc
  apply lift_limit (F := fun i N => insertA X f w (s.p i) (s.c N) -
    corrA P.R (s.p i) (s.c N) ((V,f) :: w)) _ (hV f w h)
  apply ((a.selected_insert m s f w h).sub b).congr
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by ring

theorem Aligned.matched (a : Aligned X D) (m : Meeting X) : MassZero X where
  words := a.words
  plus s V hV f w h := by
    have key := tiny_of_iterLim (a.selected_plus m s V hV f w h)
    simp only [sub_zero] at key
    exact key

#print axioms MassLift.Meeting
#print axioms MassLift.bounded_coords
#print axioms MassLift.same_meeting
#print axioms MassLift.change
#print axioms MassLift.change_apply
#print axioms MassLift.change_target
#print axioms MassLift.Aligned.selected_insert
#print axioms MassLift.Aligned.selected_plus
#print axioms MassLift.Aligned.matched

end MassLift
end
