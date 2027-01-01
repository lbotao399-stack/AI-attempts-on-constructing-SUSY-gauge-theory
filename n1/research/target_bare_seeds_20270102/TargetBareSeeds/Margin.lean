import TargetBareDifferences.Order
import TargetReconstruction.Bounds.Compose

/-! At a fixed period every separated word has room to move its test functions, including across the seam. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetReconstruction.Bounds
open scoped SchwartzMap
variable {V : Type} {d ε : ℝ} {k : ℕ} {K : Fin k → Set Space}

def thick (A : Set Space) (r : ℝ) : Set Space :=
  (fun xy : Space × Space => xy.1 + xy.2) '' (A ×ˢ Metric.closedBall 0 r)

theorem thick_compact {A : Set Space} (h : IsCompact A) (r : ℝ) :
    IsCompact (thick A r) :=
  (h.prod (isCompact_closedBall (0 : Space) r)).image (continuous_fst.add continuous_snd)

theorem thick_add {A : Set Space} {r : ℝ} {x t : Space} (hx : x ∈ A) (ht : ‖t‖ ≤ r) :
    x + t ∈ thick A r :=
  ⟨(x,t),⟨hx,Metric.mem_closedBall.mpr (by simpa using ht)⟩,rfl⟩

theorem thick_sub {A : Set Space} {r : ℝ} (hr : 0 ≤ r) : A ⊆ thick A r := by
  intro x hx
  simpa using thick_add hx (show ‖(0 : Space)‖ ≤ r by simpa using hr)

theorem thick_room (h : OnTorus d k K) :
    ∃ r > 0, OnTorus d k (fun j => thick (K j) r) := by
  obtain ⟨hc, a, ha, hsep⟩ := h
  refine ⟨a/4,by positivity,fun j => thick_compact (hc j) _,a/2,by positivity,?_⟩
  rintro i j hij _ ⟨⟨x,s⟩,⟨hx,hs⟩,rfl⟩ _ ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩ n
  have hs' : ‖s‖ ≤ a/4 := by simpa using Metric.mem_closedBall.mp hs
  have ht' : ‖t‖ ≤ a/4 := by simpa using Metric.mem_closedBall.mp ht
  let z : Space := d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)
  have hl : a ≤ ‖x - y - z‖ := hsep i j hij x hx y hy n
  change a/2 ≤ ‖x + s - (y + t) - z‖
  have e := norm_sub_le (x + s - (y + t) - z) (s - t)
  rw [show x + s - (y + t) - z - (s - t) = x - y - z by abel] at e
  linarith [norm_sub_le s t]

theorem torus_word {v : Fin k → V} {g : Fin k → Test}
    (h : Separate d (word v g)) : OnTorus d k (fun i => tsupport (g i)) := by
  obtain ⟨a,ha,hc,hpair⟩ := h
  exact ⟨fun i => hc _ (List.mem_ofFn.mpr ⟨i,rfl⟩),a,ha,List.pairwise_ofFn.mp hpair⟩

end
end TargetBareSeeds

#print axioms TargetBareSeeds.thick
#print axioms TargetBareSeeds.thick_compact
#print axioms TargetBareSeeds.thick_add
#print axioms TargetBareSeeds.thick_sub
#print axioms TargetBareSeeds.thick_room
#print axioms TargetBareSeeds.torus_word
