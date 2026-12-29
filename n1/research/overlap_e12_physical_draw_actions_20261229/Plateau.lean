import TermSplit

noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000


open Finset Filter Topology

variable {ι X E : Type*}

/-- Positions are distinct labels even when their spacetime points agree. -/
def markMask (L : Finset ι) (f : ι → X → ℝ) (x : X) :=
  1 - ∏ i ∈ L, (1 - f i x)

theorem no_mark (f : ι → X → ℝ) (x : X) : markMask ∅ f x = 0 := by
  simp [markMask]

theorem insert_mark [DecidableEq ι] (L : Finset ι) {i : ι} (hi : i ∉ L)
    (f : ι → X → ℝ) (x : X) :
    markMask (insert i L) f x = markMask L f x + f i x * (1-markMask L f x) := by
  rw [markMask, prod_insert hi, markMask]
  ring

variable [TopologicalSpace X]

theorem near_mark (L : Finset ι) (f : ι → X → ℝ) (x : X)
    (i : ι) (hi : i ∈ L) (hf : f i =ᶠ[𝓝 x] fun _ => 1) :
    markMask L f =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [hf] with y hy
  change f i y = 1 at hy
  have z : ∏ j ∈ L, (1 - f j y) = 0 :=
    prod_eq_zero hi (by rw [hy, sub_self])
  simp only [markMask,z,sub_zero]

theorem away_mark (L : Finset ι) (f : ι → X → ℝ) (x : X)
    (hf : ∀ i ∈ L, f i =ᶠ[𝓝 x] fun _ => 0) :
    markMask L f =ᶠ[𝓝 x] fun _ => 0 := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ L, f i y = 0 :=
    (eventually_all_finset L).mpr hf
  filter_upwards [h] with y hy
  unfold markMask
  have u : ∏ i ∈ L, (1-f i y) = 1 := prod_eq_one (fun i hi => by rw [hy i hi, sub_zero])
  rw [u, sub_self]

theorem meeting_germ (L A : Finset ι) (f : ι → X → ℝ) (x : X)
    (h : ¬ Disjoint A L) (hf : ∀ i ∈ A, f i =ᶠ[𝓝 x] fun _ => 1)
    (u : X → ℝ) :
    (fun y => markMask L f y * u y) =ᶠ[𝓝 x] u := by
  obtain ⟨i,ha,hl⟩ := Finset.not_disjoint_iff.mp h
  filter_upwards [near_mark L f x i hl (hf i ha)] with y hy
  change markMask L f y = 1 at hy
  rw [hy, one_mul]

/-- Works for any jet order, including scalar and field outputs. -/
theorem meeting_jet (L A : Finset ι) (f : ι → X → ℝ) (x : X)
    (h : ¬ Disjoint A L) (hf : ∀ i ∈ A, f i =ᶠ[𝓝 x] fun _ => 1)
    (J : (X → ℝ) → E) (locality : ∀ u v, u =ᶠ[𝓝 x] v → J u = J v)
    (u : X → ℝ) : J (fun y => markMask L f y * u y) = J u :=
  locality _ _ (meeting_germ L A f x h hf u)

#print axioms Overlap.PhysicalDraw.markMask
#print axioms Overlap.PhysicalDraw.no_mark
#print axioms Overlap.PhysicalDraw.insert_mark
#print axioms Overlap.PhysicalDraw.near_mark
#print axioms Overlap.PhysicalDraw.away_mark
#print axioms Overlap.PhysicalDraw.meeting_germ
#print axioms Overlap.PhysicalDraw.meeting_jet

end Overlap.PhysicalDraw
