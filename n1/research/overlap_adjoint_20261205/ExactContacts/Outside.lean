import ExactContacts.Surviving

/-!
# The original signal and all separated upper bounds outside gauge tubes
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open MagneticVacuum

variable {P : Programme} (X : Xi.Auxiliary P)
    (S : ∀ _i N : ℕ, Set (Config (X.size N)))

def Preserved : Prop :=
  (∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < remaining X S i N) ∧
  (Signal X ↔ RetainedMargin X S) ∧
  ((∀ f g : GoT.Test, SepP X.d [f,g] →
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔ RetainedBound X S)

theorem outside :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : ∀ _i N : ℕ, Set (Config (X.size N)),
      (∀ᶠ i in atTop, ∀ᶠ N in atTop, MeasurableSet (S i N) ∧ scarce δ (S i N)) →
        Preserved X S := by
  obtain ⟨δ,v,r,p,h⟩ := comparison X
  refine ⟨δ,v,fun T t => ⟨?_,signal_retained X T p (h T t),pairs_retained X T p (h T t)⟩⟩
  filter_upwards [h T t] with i a
  filter_upwards [a] with N z
  linarith only [z.2.1,original_pos X i N]

theorem outside_tubes {K : ℝ} (k : 0 < K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (m : ℕ → ℕ → ℕ)
      (U : ∀ i N, Fin (m i N) → Config (X.size N)),
      (∀ᶠ i in atTop, ∀ᶠ N in atTop, (m i N:ℝ) ≤ K^((X.size N)^4)) →
        Preserved X (fun i N => ⋃ j, tube (U i N j) (ρ/X.size N)) := by
  obtain ⟨δ,v,h⟩ := outside X
  obtain ⟨ρ,p,_,w⟩ := tube_radius k v
  refine ⟨ρ,p,fun m U z => h _ ?_⟩
  filter_upwards [z] with i a
  filter_upwards [a] with N u
  exact ⟨(isOpen_iUnion fun _ => tube_open _ _).measurableSet,
    w _ (Fin (m i N)) (by simpa using u) (U i N)⟩

theorem outside_shrinking (U : ∀ _i N, Config (X.size N)) (w : ℕ → ℕ → ℝ)
    (h : ∀ i, Tendsto (fun N => (X.size N:ℝ) * w i N) atTop (𝓝 0)) :
    Preserved X (fun i N => tube (U i N) (w i N)) := by
  obtain ⟨δ,v,y⟩ := outside X
  obtain ⟨ρ,p,_,a⟩ := tube_radius one_pos v
  apply y
  refine .of_forall fun i => ?_
  filter_upwards [(h i).eventually_le_const p] with N b
  have u := a (X.size N) Unit (by simp) (fun _ => U i N)
  have e : w i N ≤ ρ/X.size N := (le_div_iff₀' (by exact_mod_cast NeZero.pos (X.size N))).mpr b
  letI : IsProbabilityMeasure (linkMeasure (X.size N)) := by unfold linkMeasure; infer_instance
  refine ⟨(tube_open _ _).measurableSet,le_trans (measureReal_mono ?_) u⟩
  rintro A ⟨g,t⟩
  exact Set.mem_iUnion.mpr ⟨(),g,(patch_mem _ _ _).mpr fun l =>
    ((patch_mem _ _ _).mp t l).trans_le e⟩

end ExactContacts.Marked
