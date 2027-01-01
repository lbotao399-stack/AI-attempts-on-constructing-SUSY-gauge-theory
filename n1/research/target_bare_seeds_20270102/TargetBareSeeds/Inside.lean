import TargetBareSeeds.Packet

/-! A term of an expansion stays in its original support. This includes the numerical margin on the torus, an open half and the closed fundamental cube. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
variable {V W A B : Type}
def inside (v : Word V) (w : Word W) :=
  List.Forall₂ (fun e e' => tsupport e.2 ⊆ tsupport e'.2) v w

theorem expansion_inside (q : Packet V W) {v : Word V} (hv : v ∈ expand q) :
    inside v (body q) := by
  induction q generalizing v with
  | nil =>
    simp only [expand,List.mem_singleton] at hv
    subst v
    exact .nil
  | cons e q ih =>
    obtain ⟨⟨r,f⟩,s⟩ := e
    rw [expand,prepend,List.mem_flatMap] at hv
    obtain ⟨z,hz,ez⟩ := hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ez
    exact .cons (seed_support hz) (ih hu)

variable {v : Word V} {w : Word W} {d ε : ℝ}

theorem inside.origin (h : inside v w) (e : V × Test) (he : e ∈ v) :
    ∃ z ∈ w, tsupport e.2 ⊆ tsupport z.2 := by
  induction h with
  | nil => cases he
  | @cons a b l t h _ ih =>
    rcases List.mem_cons.mp he with rfl|hl
    · exact ⟨b,List.mem_cons_self,h⟩
    · obtain ⟨z,hz,hs⟩ := ih hl
      exact ⟨z,List.mem_cons_of_mem _ hz,hs⟩

theorem inside.apart (h : inside v w) (hw : Apart d ε w) : Apart d ε v := by
  induction h with
  | nil => exact ⟨by simp,.nil⟩
  | @cons a b l t h ht ih =>
    simp only [Apart,List.forall_mem_cons,List.pairwise_cons] at hw
    have tail := ih ⟨hw.1.2,hw.2.2⟩
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,tail.2⟩⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|hl
      · exact hw.1.1.of_isClosed_subset (isClosed_tsupport _) h
      · exact tail.1 e hl
    · intro e he x hx y hy n
      obtain ⟨z,hz,hs⟩ := inside.origin ht e he
      exact hw.2.1 z hz x (h hx) y (hs hy) n

theorem inside.sep (h : inside v w) (hw : Separate d w) : Separate d v := by
  obtain ⟨a,hp,s⟩ := hw
  exact ⟨a,hp,h.apart s⟩

theorem inside.half (h : inside v w) (hw : InHalf d w) : InHalf d v := by
  intro e he x hx
  obtain ⟨z,hz,hs⟩ := h.origin e he
  exact hw z hz x (hs hx)

theorem inside.cube (h : inside v w)
    (hw : ∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ d / 2) :
    ∀ e ∈ v, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ d / 2 := by
  intro e he x hx
  obtain ⟨z,hz,hs⟩ := h.origin e he
  exact hw z hz x (hs hx)

end
end TargetBareSeeds

#print axioms TargetBareSeeds.inside
#print axioms TargetBareSeeds.expansion_inside
#print axioms TargetBareSeeds.inside.origin
#print axioms TargetBareSeeds.inside.apart
#print axioms TargetBareSeeds.inside.sep
#print axioms TargetBareSeeds.inside.half
#print axioms TargetBareSeeds.inside.cube
