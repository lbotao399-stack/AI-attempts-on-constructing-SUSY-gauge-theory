import MassLift.BothSides
import MassLift.UnitControl

/-! Boundedness of each fixed separated reading, without passing to a subsequence. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open XuGap.CommonOS
open LatticeGap.Xi (Auxiliary SepA SepP tests IterLim corrA)
variable {P : Programme} {X : Auxiliary P} {k : ℕ}

def boundedArray (F : ℕ → ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F i N‖ ≤ B

theorem bounded_stable : Stable boundedArray := by
  constructor
  · exact ⟨0, Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp⟩
  · rintro a b ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D, ?_⟩
    filter_upwards [hC,hD] with i hi hj
    filter_upwards [hi,hj] with N hn hm
    exact (norm_add_le _ _).trans (add_le_add hn hm)
  · rintro c a ⟨C,hC⟩
    refine ⟨‖c‖*C, ?_⟩
    filter_upwards [hC] with i hi
    filter_upwards [hi] with N hN
    simpa only [Pi.smul_apply, norm_smul] using
      mul_le_mul_of_nonneg_left hN (norm_nonneg c)

theorem bounded_all {L : Type} [AddCommGroup L] [Module ℂ L] {G : Set L}
    {F : ArrayOf L} {U : Set Point} {R : Set (Point × Point)}
    (hG : Submodule.span ℂ G = ⊤) (sep : Separate F) (b : RegionControl F G U R)
    {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c)
    (V : Fin k → L) (f : Tests k) (hf : GoodRegion U R (supported f)) :
    boundedArray (fun i N => F (p i) (c N) k V f) := by
  refine by_labels (sep.both p c k f) bounded_stable hG ?_ V
  intro W
  obtain ⟨C,r,h⟩ := (b k _ (fun j => (W j).property) _ hf).along hp hc
  exact ⟨C * ∏ j, size r (f j),h.mono fun _ hi => hi f (fun _ => Set.Subset.rfl)⟩

def FixedReadings (P : Programme) : Prop :=
  ∀ (s : Selection P.R) (l : BoundsSplit.Word), SepA (tests l) →
    boundedArray (fun i N => corrA P.R (s.p i) (s.c N) l)

theorem bounded_ordinary {G : Set Label} (hG : Submodule.span ℂ G = ⊤)
    (sep : Separate (wordArray (corrA P.R))) (h : UnitControl P.R G) :
    FixedReadings P := by
  intro s l hl
  have a := bounded_all hG sep (ordinary_control h) s.hp s.hc
    (fun j : Fin l.length => (l.get j).1) (fun j => (l.get j).2)
    ((ordinary_region _).1 (by rwa [as_tests]))
  have e : (fun j : Fin l.length => ((l.get j).1,(l.get j).2)) = l.get := rfl
  simpa only [wordArray, e, List.ofFn_get] using a

#print axioms MassLift.boundedArray
#print axioms MassLift.bounded_stable
#print axioms MassLift.bounded_all
#print axioms MassLift.FixedReadings
#print axioms MassLift.bounded_ordinary

end MassLift
end
