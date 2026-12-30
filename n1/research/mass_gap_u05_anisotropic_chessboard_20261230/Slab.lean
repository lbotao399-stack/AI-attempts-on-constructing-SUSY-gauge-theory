import StripBound.Band

/-! Admissibility is stable under joining adjacent slabs. -/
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
def Boxed (d δ : ℝ) (w : Word) :=
  ∀ ν, Band ν (-(d/2)+δ) (d/2-δ) w

structure Safe (A : Finset Label) (d δ : ℝ) (w : Word) : Prop where
  labels : ∀ p ∈ w, p.1 ∈ A
  sep : w.Pairwise (Sep δ)
  inside : Boxed d δ w

structure Slab (A : Finset Label) (d δ : ℝ) (μ : Fin 4) (a b : ℝ) (w : Word) : Prop where
  labels : ∀ p ∈ w, p.1 ∈ A
  sep : w.Pairwise (Sep δ)
  own : Band μ (a+δ) (b-δ) w
  transverse : ∀ ν, ν ≠ μ → Band ν (-(d/2)+δ) (d/2-δ) w

theorem Boxed.inside (h : Boxed (tr.side i) δ w) : Inside tr i δ w := by
  intro p hp x hx μ
  have e := h μ p hp x hx
  rw [abs_le]
  exact ⟨by linarith,e.2⟩

theorem Slab.nil (A : Finset Label) (d δ : ℝ) (μ : Fin 4) (a b : ℝ) :
    Slab A d δ μ a b [] :=
  ⟨by simp,by simp,Band.nil _ _ _,fun _ _ => Band.nil _ _ _⟩

theorem Slab.safe (h : Slab A d δ μ a b w) (l : -(d/2) ≤ a) (r : b ≤ d/2) :
    Safe A d δ w := by
  refine ⟨h.labels,h.sep,?_⟩
  intro ν
  by_cases he : ν = μ
  · subst ν
    exact h.own.widen (by linarith) (by linarith)
  exact h.transverse _ he

theorem Slab.join (h : Slab A d δ μ a b u) (k : Slab A d δ μ b c v)
    (l : a ≤ b) (r : b ≤ c) (p : 0 ≤ δ) : Slab A d δ μ a c (u ++ v) where
  labels _ hp := (List.mem_append.mp hp).elim (h.labels _) (k.labels _)
  sep := List.pairwise_append.2 ⟨h.sep,k.sep,h.own.clear k.own (by linarith)⟩
  own := (h.own.widen le_rfl (by linarith : b-δ ≤ c-δ)).join (k.own.widen (by linarith) le_rfl)
  transverse ν hn := (h.transverse ν hn).join (k.transverse ν hn)

theorem Slab.slide_by (h : Slab A d δ μ a b w) (t : ℝ) :
    Slab A d δ μ (a+t) (b+t) (slide μ t w) where
  labels p hp := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
    exact h.labels q hq
  sep := by
    unfold slide
    rw [List.pairwise_map]
    refine h.sep.imp fun {p q} hpq x hx y hy => ?_
    simpa using hpq _ (shiftT_supp hx) _ (shiftT_supp hy)
  own := (h.own.slide_own t).widen (by linarith) (by linarith)
  transverse ν hn := (h.transverse ν hn).slide_other hn t

theorem Slab.reflect {θ : Fin 4 → Label → Label} (h : Slab A d δ μ a b w)
    (s : ∀ V ∈ A, θ μ V ∈ A) : Slab A d δ μ (-b) (-a) (reflW θ μ w) where
  labels p hp := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact s _ (h.labels q hq)
  sep := by
    unfold reflW
    rw [List.pairwise_reverse,List.pairwise_map]
    refine h.sep.imp fun {p q} hpq x hx y hy => ?_
    have e := hpq.symm _ (reflT_supp hx) _ (reflT_supp hy)
    rwa [← map_sub,LinearIsometryEquiv.norm_map] at e
  own := (h.own.flip_own θ).widen (by linarith) (by linarith)
  transverse ν hn := (h.transverse ν hn).flip_other hn θ

theorem Slab.mate {θ : Fin 4 → Label → Label} (h : Slab A d δ μ 0 ℓ w)
    (s : ∀ V ∈ A, θ μ V ∈ A) : Slab A d δ μ 0 ℓ (reflected θ μ ℓ w) := by
  simpa only [reflected,neg_add_cancel,neg_zero,zero_add] using (h.reflect s).slide_by ℓ

#print axioms StripBound.Boxed
#print axioms StripBound.Safe
#print axioms StripBound.Slab
#print axioms StripBound.Boxed.inside
#print axioms StripBound.Slab.nil
#print axioms StripBound.Slab.safe
#print axioms StripBound.Slab.join
#print axioms StripBound.Slab.slide_by
#print axioms StripBound.Slab.reflect
#print axioms StripBound.Slab.mate

end StripBound
end
