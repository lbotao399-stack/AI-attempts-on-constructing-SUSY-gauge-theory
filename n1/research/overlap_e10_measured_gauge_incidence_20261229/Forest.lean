import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.GaugeIncidence
set_option maxHeartbeats 1000000

open Finset

variable {ι G V : Type*} [DecidableEq ι]

/-- Dependence on the surviving coordinate set. -/
def readsOnly (B : (ι → G) → V) (S : Finset ι) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → B x = B y

/-- A permitted move fills one incident coordinate freely, changing
    only that coordinate and variables already removed. -/
def freeAt (B : (ι → G) → V) (S : Finset ι) (e : ι) : Prop :=
  ∀ x z, ∃ y, B x = B y ∧ y e = z ∧ ∀ i ∈ S, i ≠ e → y i = x i

theorem prune_one {B : (ι → G) → V} {S : Finset ι} {e : ι}
    (hb : readsOnly B S) (hm : freeAt B S e) : readsOnly B (S.erase e) := by
  intro x y hxy
  obtain ⟨w, hw, he, hs⟩ := hm x (y e)
  refine hw.trans (hb w y ?_)
  intro i hi
  by_cases h : i = e
  · subst i
    exact he
  · exact (hs i hi h).trans (hxy i (mem_erase.mpr ⟨h, hi⟩))

/-- If every larger surviving set admits another free move,
    the final test reads only the core. -/
theorem prune_to {B : (ι → G) → V} (C E : Finset ι) (hce : C ⊆ E)
    (hb : readsOnly B E)
    (step : ∀ S : Finset ι, C ⊆ S → S ⊆ E → S ≠ C →
      ∃ e ∈ S, e ∉ C ∧ freeAt B S e) : readsOnly B C := by
  suffices ∀ S : Finset ι, C ⊆ S → S ⊆ E → readsOnly B S → readsOnly B C from
    this E hce (Subset.refl _) hb
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hc hs hd
    by_cases heq : S = C
    · rwa [← heq]
    obtain ⟨e, he, hec, hf⟩ := step S hc hs heq
    apply ih (S.erase e) (erase_ssubset he)
    · intro i hi
      exact mem_erase.mpr ⟨fun h => hec (h ▸ hi), hc hi⟩
    · exact (erase_subset e S).trans hs
    · exact prune_one hd hf

theorem prune_all {B : (ι → G) → V} (E : Finset ι) (hb : readsOnly B E)
    (step : ∀ S : Finset ι, S ⊆ E → S.Nonempty → ∃ e ∈ S, freeAt B S e)
    (x y : ι → G) : B x = B y := by
  apply prune_to ∅ E (empty_subset _) hb _ x y
  · simp
  intro S _ hs hn
  obtain ⟨e, he, hf⟩ := step S hs (nonempty_iff_ne_empty.mpr hn)
  exact ⟨e, he, by simp, hf⟩

omit [DecidableEq ι] in
theorem missed_support {B : (ι → G) → V} {C : Finset ι} (h : readsOnly B C)
    {D : Finset ι} (hd : Disjoint C D) (x y : ι → G) (hs : ∀ i ∉ D, x i = y i) :
    B x = B y :=
  h x y (fun i hi => hs i (fun hm => disjoint_left.mp hd hi hm))

#print axioms Overlap.GaugeIncidence.readsOnly
#print axioms Overlap.GaugeIncidence.freeAt
#print axioms Overlap.GaugeIncidence.prune_one
#print axioms Overlap.GaugeIncidence.prune_to
#print axioms Overlap.GaugeIncidence.prune_all
#print axioms Overlap.GaugeIncidence.missed_support

end Overlap.GaugeIncidence
