import StripBound.Recentering
import StripBound.ChargeShift

/-! The two limits are taken in order. A different ultrafilter may be used in each box. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
open MassLift
variable {R : Renormalization tr} {z₀ : Scalar}
def letters (w : Word) := fun j : Fin w.length => (w.get j).1

def testsOf (w : Word) := fun j : Fin w.length => (w.get j).2

theorem recover (w : Word) : BoundsSplit.word (letters w) (testsOf w) = w :=
  List.ofFn_get _

theorem in_order (hw : Ordered w) : TimeOrdered (testsOf w) :=
  ⟨fun j => hw.1 _ (List.get_mem w j),List.pairwise_iff_get.mp hw.2⟩

theorem disjoint_tests (hw : Ordered w) : Apart (testsOf w) :=
  ⟨(in_order hw).1,fun i j hij => Set.disjoint_left.mpr fun x a b =>
    (lt_irrefl _) ((in_order hw).2 i j hij x a x b)⟩

theorem to_row (e : Leaves R z₀ D) (s : Selection R) (hw : Ordered w) :
    ∃ v : ℕ → ℂ, Tendsto v atTop (𝓝 (val s.S w)) ∧
    ∀ᶠ i in atTop, ∀ 𝒰 : Ultrafilter ℕ, ↑𝒰 ≤ map s.c atTop →
      Tendsto (fun N => wordVal D.R (MassLift.mean D.R) (s.p i) N w) 𝒰 (𝓝 (v i)) := by
  obtain ⟨box,b⟩ := s.limit
  obtain ⟨h₁,h₂⟩ := b _ (letters w) (testsOf w) (in_order hw)
  refine ⟨_,h₂,?_⟩
  have g := all_labels e.conventions.span (recenter_both e) (disjoint_tests hw) (letters w)
  filter_upwards [h₁,s.hp.tendsto_atTop.eventually g] with i hi hg 𝒰 hu
  have a : Tendsto (fun N => R.corr (s.p i) N (letters w) (testsOf w))
      (map s.c atTop) (𝓝 (box i _ (letters w) (testsOf w))) := by
    rw [Tendsto,map_map]
    exact hi
  have h := (hg.mono_left (hu.trans s.hc.tendsto_atTop)).add (a.mono_left hu)
  simp only [gap,sub_add_cancel,zero_add] at h
  simpa only [← from_labels,recover] using h

theorem selection_bound (e : Leaves R z₀ D) (s : Selection R) (hw : Ordered w)
    (h : ∀ᶠ i in atTop, ∀ 𝒰 : Ultrafilter ℕ, ↑𝒰 ≤ (atTop : Filter ℕ) → RawCharge D i 𝒰 w X) :
    ‖val s.S w‖ ≤ X := by
  obtain ⟨v,hv,q⟩ := to_row e s hw
  apply le_of_tendsto hv.norm
  filter_upwards [q,s.hp.tendsto_atTop.eventually h] with i hi hi'
  let 𝒰 := Ultrafilter.of (map s.c atTop)
  have u : (𝒰 : Filter ℕ) ≤ map s.c atTop := Ultrafilter.of_le _
  obtain ⟨z,hz,hz'⟩ := (hi' 𝒰 (u.trans s.hc.tendsto_atTop)).center
  rwa [tendsto_nhds_unique (hi _ u) hz]

#print axioms StripBound.letters
#print axioms StripBound.testsOf
#print axioms StripBound.recover
#print axioms StripBound.in_order
#print axioms StripBound.disjoint_tests
#print axioms StripBound.to_row
#print axioms StripBound.selection_bound

end StripBound
end
