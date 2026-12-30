import MassLift.Near
import MassLift.ReadingBounds

/-! Matching the two inverse images suffices for every separated ordered list. -/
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
open LatticeDag.OneMap (Fam fam plusFam CarriesPlus)
variable {s : Selection P.R} {E : FieldNodes.Euclid P}

/-- Only one target is used. The approximate equality is on the
coefficient vectors, after solving the two finite linear systems. -/
def CloseSolutions (X : Auxiliary P) : Prop :=
  ∀ s : Selection P.R, ∃ (x z : Indices → Coords) (B : ℝ),
    (∀ᶠ t in stages, ‖x t‖ ≤ B ∧
      table (atZero X) s.p s.c t (chart (x t)) = desired X s.p s.c t ∧
      table P.R s.p s.c t (chart (z t)) = desired X s.p s.c t) ∧
      Tendsto (fun t => x t - z t) stages (𝓝 0)

theorem Directions.close (dir : Directions X) : CloseSolutions X := by
  obtain ⟨_,_,d⟩ := dir
  intro s
  obtain ⟨ha,hz⟩ := d s
  obtain ⟨B,hB⟩ := bounded_coords hz.2
  refine ⟨running (atZero X) X s.p s.c,running P.R X s.p s.c,B,?_,?_⟩
  · filter_upwards [hB,hz.1,ha.1] with t ht hu hv
    exact ⟨ht,hu.2,hv.2⟩
  · simpa only [sub_self] using hz.2.sub ha.2

theorem Meeting.close (m : Meeting X) : CloseSolutions X := by
  intro s
  obtain ⟨x,B,h⟩ := m s
  refine ⟨x,x,B,h.mono (fun _ ht => ⟨ht.1,ht.2.2,ht.2.1⟩),?_⟩
  simp only [sub_self]
  exact tendsto_const_nhds

theorem close_insert (m : CloseSolutions X) (b : FixedReadings P)
    (o : Ordinary X s) (f : Test) (w : Word) (h : SepA (f :: tests w)) :
    Tiny fun i N => insert0 X f w (s.p i) (s.c N) - insertA X f w (s.p i) (s.c N) := by
  obtain ⟨x,z,B,hx,hz⟩ := m s
  let A (t : Indices) := front P.R (s.p t.1) (s.c t.2) f w ∘ₗ (Label.dim 6).subtype
  let H (t : Indices) := front (atZero X) (s.p t.1) (s.c t.2) f w ∘ₗ (Label.dim 6).subtype
  have bd : ∀ V, ∃ C : ℝ, ∀ᶠ t in stages, ‖A t V‖ ≤ C := by
    intro V
    simp only [A, LinearMap.comp_apply, Submodule.subtype_apply, front_apply]
    exact b s ((V.val,f) :: w) h
  have hv : ∀ V, Tendsto (fun t => H t V - A t V) stages (𝓝 0) := by
    intro V
    simp only [A,H,LinearMap.comp_apply,Submodule.subtype_apply,front_apply]
    exact tiny_stages.1 (o ((V.val,f) :: w) h)
  rw [tiny_stages]
  apply (near_read basis H A bd hv (hx.mono fun _ ht => ht.1) hz).congr'
  filter_upwards [hx] with t ht
  change front (atZero X) _ _ f w (chart (x t)).val -
    front P.R _ _ f w (chart (z t)).val = _
  rw [front_goal _ _ _ _ ht.2.1, front_goal _ _ _ _ ht.2.2,target0,targetA]
  rfl

theorem close_mass (m : CloseSolutions X) (b : FixedReadings P)
    (o : ∀ s, Ordinary X s) : MassZero X where
  words := o
  plus s V hV f w h := by
    have ha : IterLim (fun i N => insertA X f w (s.p i) (s.c N) -
        corrA P.R (s.p i) (s.c N) ((V,f) :: w)) 0 := hV f w h
    have t := ((tiny_stages.1 (close_insert m b (o s) f w h)).add
      (staged_limit ha)).sub (tiny_stages.1 (o s ((V,f) :: w) h))
    rw [tiny_stages]
    simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right,add_zero,sub_zero] using t

#print axioms MassLift.CloseSolutions
#print axioms MassLift.Directions.close
#print axioms MassLift.Meeting.close
#print axioms MassLift.close_insert
#print axioms MassLift.close_mass

end MassLift
end
