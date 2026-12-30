import MassLift.FromProbes

/-! Preserve the inner limit in the two-letter comparison. -/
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

theorem Vanish.adjust_left {z H A : ℕ → ℕ → ℂ}
    (v : Vanish fun i N => H i N - A i N) (b : Controlled A)
    (h : ∀ᶠ i in atTop, Tendsto (z i) atTop (𝓝 1)) :
    Vanish fun i N => z i N * H i N - A i N := by
  have g : Vanish fun i N => z i N - 1 := by
    filter_upwards [h] with i hi
    simpa only [sub_self] using hi.sub (tendsto_const_nhds (x := (1 : ℂ)))
  have k : Controlled z := Controlled.of_limits (h.mono fun _ hi => ⟨1,hi⟩)
  apply ((v.scale k).add (g.scale b)).congr
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by ring

theorem Aligned.slot_insert (a : Aligned X D) (b : FixedReadings P)
    (top : ScaledTop X u) (hu : Unity u) (s : Selection P.R) (fit : Fits P.R X s)
    (f : Test) (w : Word) (h : SepA (f :: tests w)) :
    Vanish fun i N => insert0 X f w (s.p i) (s.c N) - insertA X f w (s.p i) (s.c N) := by
  obtain ⟨x,B,hx⟩ := fit
  have hB := hx.mono (fun _ ht => ht.1)
  let A (t : Indices) := front P.R (s.p t.1) (s.c t.2) f w ∘ₗ (Label.dim 6).subtype
  let H (t : Indices) := front (atZero X) (s.p t.1) (s.c t.2) f w ∘ₗ (Label.dim 6).subtype
  let F (t : Indices) := selectedUnit s u t • H t - A t
  have hv : ∀ V, Vanish fun i N => F (i,N) V := by
    intro V
    have k : Controlled (fun i N => A (i,N) V) := by
      simp only [A,LinearMap.comp_apply,Submodule.subtype_apply,front_apply]
      obtain ⟨C,hC⟩ := b s ((V.val,f) :: w) h
      exact hC.mono fun _ hi => ⟨C,hi⟩
    have v : Vanish fun i N => H (i,N) V - A (i,N) V := by
      simp only [H,A,LinearMap.comp_apply,Submodule.subtype_apply,front_apply]
      exact (a.late (l := (V.val,f) :: w) h).select s.hp s.hc
    exact v.adjust_left (z := fun i N => selectedUnit s u (i,N)) k (hu.selected s)
  refine (fixed_read basis (x := x) (B := B) hB F hv).congr ?_
  apply (at_each (Q := fun i N => F (i,N) (chart (x (i,N))) =
    insert0 X f w (s.p i) (s.c N) - insertA X f w (s.p i) (s.c N))).mp
  filter_upwards [top.transfer s,hx] with t ht he
  change selectedUnit s u t • H t (chart (x t)) - A t (chart (x t)) = _
  rw [← map_smul,← map_smul]
  change front (atZero X) _ _ f w (chart (selectedUnit s u t • x t)).val -
    front P.R _ _ f w (chart (x t)).val = _
  rw [front_goal _ _ _ _ ((ht (x t)).trans he.2),front_goal _ _ _ _ he.2,target0,targetA]
  rfl

theorem Aligned.slot_plus (a : Aligned X D) (b : FixedReadings P)
    (top : ScaledTop X u) (hu : Unity u) (fr : FieldNodes.FreeLimit P E)
    (s : Selection P.R) (V : Label) (hV : PlusInA X s V)
    (f : Test) (w : Word) (h : SepA (f :: tests w)) :
    IterLim (fun i N => insert0 X f w (s.p i) (s.c N) -
      corr0 X (s.p i) (s.c N) ((V,f) :: w)) 0 := by
  have hv := (a.late (l := (V,f) :: w) h).select s.hp s.hc
  apply lift_limit (F := fun i N => insertA X f w (s.p i) (s.c N) -
    corrA P.R (s.p i) (s.c N) ((V,f) :: w)) _ (hV f w h)
  apply ((a.slot_insert b top hu s (fits_positive b fr hV) f w h).sub hv).congr
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by ring

#print axioms MassLift.Vanish.adjust_left
#print axioms MassLift.Aligned.slot_insert
#print axioms MassLift.Aligned.slot_plus

end MassLift
end
