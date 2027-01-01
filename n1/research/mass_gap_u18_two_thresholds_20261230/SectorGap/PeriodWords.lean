import SectorGap.PeriodMoments
import SectorGap.PeriodShift

/-!
# The fixed P word test on a countable spanning set of labels

The spanning set can be chosen before the trajectory. No countable
restriction of the test functions is made at this stage.
-/

noncomputable section
namespace SectorGap.PeriodBaire
open Filter Topology Function GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Split LatticeDag.Xi

variable {P : Programme} {X : Auxiliary P}

def MomentsOn (G : Set Label) (X : Auxiliary P) : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label), (∀ j, V j ∈ G) →
    ∀ f : Fin k → Test, SepP X.d (List.ofFn f) →
      ∃ R : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
        Four X (List.ofFn fun j => (V j, f j)) R i N

def Moments (X : Auxiliary P) : Prop :=
  ∃ G : Set Label, G.Countable ∧ Submodule.span ℂ G = ⊤ ∧ MomentsOn G X

theorem on_set {G : Set Label} (h : Fixed X) : MomentsOn G X := by
  intro k V _ f hf
  let l := List.ofFn fun j => (V j, f j)
  have sep : SepP X.d (tests l) := by
    unfold l
    rw [tests, List.map_ofFn]
    exact hf
  obtain ⟨C, hc⟩ := h l sep
  refine ⟨C + 1, ?_⟩
  filter_upwards [hc] with i hi
  filter_upwards [hi] with N hn
  exact (four_iff X l (C+1) i N).mpr (norm_to_parts hn)

theorem by_span {G : Set Label} (span : Submodule.span ℂ G = ⊤)
    (h : MomentsOn G X) : Fixed X := by
  have allV (k) (f : Fin k → Test) (hf : SepP X.d (List.ofFn f)) :
      ∀ V : Fin k → Label, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
        ‖famP X i N k V f‖ ≤ C := by
    refine Compact.multi_ind _ G span ?_ ?_ ?_ ?_
    · intro V hV
      obtain ⟨R, hr⟩ := h k V hV f hf
      refine ⟨R+R, ?_⟩
      filter_upwards [hr] with i hi
      filter_upwards [hi] with N hn
      exact parts_to_norm ((four_iff X _ R i N).mp hn)
    · intro V a
      refine ⟨0, Eventually.of_forall fun i => Eventually.of_forall fun N => ?_⟩
      rw [(multiP X).zeroL, norm_zero]
    · rintro V a x y ⟨A, hx⟩ ⟨B, hy⟩
      refine ⟨A+B, ?_⟩
      filter_upwards [hx, hy] with i hi hj
      filter_upwards [hi, hj] with N hn hm
      rw [(multiP X).addL]
      exact (norm_add_le _ _).trans (add_le_add hn hm)
    · rintro V a c x ⟨A, hx⟩
      refine ⟨‖c‖*A, ?_⟩
      filter_upwards [hx] with i hi
      filter_upwards [hi] with N hn
      rw [(multiP X).smulL, norm_mul]
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  intro l hl
  let f : Fin l.length → Test := fun j => (l.get j).2
  have ht : tests l = List.ofFn f := by
    conv_lhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [ht] at hl
  have w := allV _ f hl (fun j => (l.get j).1)
  unfold famP at w
  rwa [show (List.ofFn fun j => ((l.get j).1, f j)) = l from List.ofFn_get l] at w

theorem moments_iff (X : Auxiliary P) : Moments X ↔ Fixed X := by
  constructor
  · rintro ⟨G, _, span, h⟩
    exact by_span span h
  · intro h
    obtain ⟨G, hG, span⟩ := label_dense
    exact ⟨G, hG, span, on_set h⟩

theorem one_set :
    ∃ G : Set Label, G.Countable ∧ Submodule.span ℂ G = ⊤ ∧
      ∀ {P : Programme} (X : Auxiliary P), MomentsOn G X ↔ PeriodicBound X := by
  obtain ⟨G, hG, span⟩ := label_dense
  refine ⟨G, hG, span, ?_⟩
  intro P X
  exact ⟨fun h => bound (by_span span h), fun h => on_set (fixed_of_bound h)⟩

#print axioms SectorGap.PeriodBaire.on_set
#print axioms SectorGap.PeriodBaire.by_span
#print axioms SectorGap.PeriodBaire.moments_iff
#print axioms SectorGap.PeriodBaire.one_set
end SectorGap.PeriodBaire
