import MassLift.Insert

/-! Transfer every witness of PlusInA, preserving even its iterated limit. -/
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
theorem lift_limit {F G : ℕ → ℕ → ℂ} {c : ℂ}
    (h : Vanish fun i N => G i N - F i N) (l : IterLim F c) : IterLim G c := by
  obtain ⟨b, hb, hc⟩ := l
  refine ⟨b, ?_, hc⟩
  filter_upwards [h, hb] with i h₁ h₂
  simpa only [sub_add_cancel, zero_add] using h₁.add h₂

theorem Aligned.word_limit (a : Aligned X D) (s : Selection P.R)
    {l : Word} (hl : SepA (tests l)) {c : ℂ}
    (h : IterLim (fun i N => corrA P.R (s.p i) (s.c N) l) c) :
    IterLim (fun i N => corr0 X (s.p i) (s.c N) l) c :=
  lift_limit ((a.late hl).select s.hp s.hc) h

/-- A comparison on the insertion suffices. There is no requirement
that V is the direction used to prove that comparison. -/
theorem Aligned.plus_limit (a : Aligned X D)
    (h : ∀ f l, SepA (f :: tests l) →
      Vanish fun i N => insert0 X f l i N - insertA X f l i N)
    (s : Selection P.R) (V : Label) (hV : PlusInA X s V) (f : Test) (l : Word)
    (hf : SepA (f :: tests l)) :
    IterLim (fun i N => insert0 X f l (s.p i) (s.c N) -
      corr0 X (s.p i) (s.c N) ((V,f) :: l)) 0 := by
  have b := a.late (l := (V,f) :: l) hf
  apply lift_limit (F := fun i N => insertA X f l (s.p i) (s.c N) -
    corrA P.R (s.p i) (s.c N) ((V,f) :: l)) _ (hV f l hf)
  apply (((h f l hf).sub b).select s.hp s.hc).congr
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by ring

/-- The draft's two-clause leaf on the actual trajectory. -/
theorem Aligned.mass_zero (a : Aligned X D) {v : ℕ → ℕ → Label} (hv : Moving v)
    (h : Represents X v) : MassZero X where
  words := a.words
  plus s V hV f l hf := by
    have key := tiny_of_iterLim (a.plus_limit (a.insertion hv h) s V hV f l hf)
    simp only [sub_zero] at key
    exact key

#print axioms MassLift.lift_limit
#print axioms MassLift.Aligned.word_limit
#print axioms MassLift.Aligned.plus_limit
#print axioms MassLift.Aligned.mass_zero

end MassLift
end
