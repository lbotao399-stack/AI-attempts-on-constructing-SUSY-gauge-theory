import MassLift.BarePairs
import MassLift.Witness

/-! Necessity of the ordered-pair test and its action on the zero-mass matrix. -/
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

def PairTest (X : Auxiliary P) : Prop :=
  ∀ (s : Selection P.R) (j : Probe), Tiny fun i N =>
    source0 X (s.p i) (s.c N) j - source X (s.p i) (s.c N) j

theorem pairs_necessary (c : CarriesPlus X) (h : MassZero X) : PairTest X := by
  obtain ⟨V,hV⟩ := witness c
  intro s j
  have a : Tiny fun i N => insert0 X j.g [(j.W,j.f)] (s.p i) (s.c N) -
      corr0 X (s.p i) (s.c N) [(V,j.g),(j.W,j.f)] :=
    h.plus s V (hV s) j.g [(j.W,j.f)] (probe_reverse j)
  have b := h.words s [(V,j.g),(j.W,j.f)] (probe_reverse j)
  have d : IterLim (fun i N => insertA X j.g [(j.W,j.f)] (s.p i) (s.c N) -
      corrA P.R (s.p i) (s.c N) [(V,j.g),(j.W,j.f)]) 0 :=
    hV s j.g [(j.W,j.f)] (probe_reverse j)
  have t := ((tiny_stages.1 a).add (tiny_stages.1 b)).sub (staged_limit d)
  rw [tiny_stages]
  simpa only [swap0, swapA, sub_add_sub_cancel, sub_sub_sub_cancel_right,
    add_zero, sub_zero] using t

theorem measured0 (o : Ordinary X s) (j : Probe) (V : Third) :
    Tendsto (fun t : Indices => back (atZero X) (s.p t.1) (s.c t.2) j V.val)
      stages (𝓝 (detector s j V)) := by
  have a := tiny_stages.1 (o [(j.W,j.f),(V.val,j.g)] (probe_sep j))
  have b := tested s j V.val
  simp only [back_pair] at b ⊢
  have t := a.add b
  simp only [sub_add_cancel, zero_add] at t
  exact t

theorem source0_limit (t : PairTest X) (s : Selection P.R) {V : Label} {j : Probe}
    (h : IterLim (fun i N => back P.R i N j V - source X i N j) 0) :
    Tendsto (fun p : Indices => source0 X (s.p p.1) (s.c p.2) j) stages
      (𝓝 (measurement s j V)) := by
  simpa only [sub_add_cancel, zero_add] using
    (tiny_stages.1 (t s j)).add (source_limit s h)

#print axioms MassLift.PairTest
#print axioms MassLift.pairs_necessary
#print axioms MassLift.measured0
#print axioms MassLift.source0_limit

end MassLift
end
