import SharedRatios

/-!
# Simultaneous extraction for separated tests with label-dependent onsets
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

variable {ι : Type*} [Countable ι]
variable {f : ι → ℕ → ℕ → ℂ}

/-- The first constant can depend on the physical period. The second can
use a different onset in each sufficiently large physical period. -/
structure FamilyBound (f : ι → ℕ → ℕ → ℂ) : Prop where
  first : ∀ x i, ∃ c, ∀ᶠ j in atTop, ‖f x i j‖ ≤ c
  second : ∀ x, ∃ c, ∀ᶠ i in atTop, ∀ᶠ j in atTop, ‖f x i j‖ ≤ c

def OrderedBoxes.refine (L : OrderedBoxes v w d A l) (u y : ℕ → ℕ)
    (hu : StrictMono u) (hy : StrictMono y) : OrderedBoxes v w d A l where
  base := L.base
  φ := L.φ ∘ u
  ψ := L.ψ ∘ y
  fine := L.fine.comp hu
  large := L.large.comp hy
  finite := L.finite
  out := L.out
  inner := fun i => ⟨(L.inner i).1,(L.inner i).2.comp hu.tendsto_atTop⟩
  outer := ⟨L.outer.1,L.outer.2.comp hy.tendsto_atTop⟩

def readsAlong (L : OrderedBoxes v w d A l) (f : ι → ℕ → ℕ → ℂ)
    (g : ι → ℕ → ℂ) (y : ι → ℂ) : Prop :=
  (∀ x i, Tendsto (fun j => f x i (L.φ j)) atTop (𝓝 (g x i))) ∧
    ∀ x, Tendsto (fun i => g x (L.ψ i)) atTop (𝓝 (y x))

theorem select_family (h : FamilyBound f) :
    ∃ L' : OrderedBoxes v w d A l, L'.value = L.value ∧
      ∃ g y, readsAlong L' f g y := by
  choose c hc using h.first
  let r (t : ι × ℕ) (j : ℕ) := f t.1 t.2 (L.φ j)
  let s (t : ι × ℕ) := Metric.closedBall (0:ℂ) (c t.1 t.2)
  have b (t : ι × ℕ) : ∀ᶠ j in atTop, r t j ∈ s t := by
    filter_upwards [L.fine.tendsto_atTop.eventually (hc t.1 t.2)] with j e
    simpa [r,s,Metric.mem_closedBall] using e
  obtain ⟨g,u,p,e⟩ := common_subsequence r s (fun _ => isCompact_closedBall _ _) b
  choose c' hc' using h.second
  have a (x : ι) : ∀ᶠ i in atTop, g (x,L.ψ i) ∈ Metric.closedBall (0:ℂ) (c' x) := by
    filter_upwards [L.large.tendsto_atTop.eventually (hc' x)] with i k
    apply Metric.isClosed_closedBall.mem_of_tendsto (e (x,L.ψ i)).2
    filter_upwards [(L.fine.comp p).tendsto_atTop.eventually k] with j hj
    simpa [r,Function.comp_def,Metric.mem_closedBall] using hj
  obtain ⟨y,q,o,t⟩ := common_subsequence (fun x i => g (x,L.ψ i))
    (fun x => Metric.closedBall (0:ℂ) (c' x)) (fun _ => isCompact_closedBall _ _) a
  exact ⟨L.refine u q p o,rfl,fun x i => g (x,i),y,
    fun x i => (e (x,i)).2,fun x => (t x).2⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.select_family
