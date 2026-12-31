import PairedWords.Neighbours

/-! The negative half is again a reflected strict word after arbitrary independent changes of the test functions. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}

theorem near_labels (h : NearList δ v w) (hv : ∀ p ∈ v, p.1 ∈ A) :
    ∀ q ∈ w, q.1 ∈ A := by
  intro q hq
  obtain ⟨p,hp,e⟩ := near_mem h hq
  exact e.1.symm ▸ hv _ hp

theorem near_axis {f : Test} {x : E4} (hx : x ∈ region f (δ/4))
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hf : ∀ y ∈ tsupport f, δ ≤ s * y μ) :
    δ/2 ≤ s * x μ := by
  obtain ⟨y,hy,z,hz,rfl⟩ := hx
  change δ/2 ≤ s * (y μ + z μ)
  have h : ‖z‖ ≤ δ/4 := by simpa [Metric.mem_closedBall] using hz
  have hm := (PiLp.norm_apply_le z μ).trans h
  rw [Real.norm_eq_abs] at hm
  have hm' := abs_le.mp hm
  rcases hs with rfl | rfl <;> linarith [hf y hy,norm_nonneg z]

theorem near_pos (hp : Strict tr i μ δ A p) (h : NearList δ p q) :
    Strict tr i μ (δ/2) A q := by
  refine ⟨near_labels h hp.1,near_inside h hp.2.1,?_,near_sep h hp.2.2.2⟩
  intro y hy x hx
  obtain ⟨r,hr,e⟩ := near_mem h hy
  simpa using near_axis (μ := μ) (e.2 hx) 1 (Or.inl rfl) (by simpa using hp.2.2.1 r hr)

theorem theta_closed (h : Conventions D) : ∀ V ∈ D.G, D.θ μ V ∈ D.G := by
  intro V hV
  obtain ⟨_,h1,h2,h3⟩ := h.orbit V hV
  exact h2 _ (h3 μ V h1)

theorem refl_box (D : Notes tr) (h : Inside tr i δ p) : Inside tr i δ (reflW D.θ μ p) := by
  intro r hr x hx ν
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
  have hm := h s hs _ (reflT_supp hx) ν
  rw [flip_apply] at hm
  split at hm <;> simpa using hm

theorem refl_sep (D : Notes tr) (h : p.Pairwise (Sep δ)) : (reflW D.θ μ p).Pairwise (Sep δ) := by
  rw [reflW,List.pairwise_reverse,List.pairwise_map]
  refine h.imp fun {a b} hpq x hx y hy => ?_
  have hm := hpq.symm _ (reflT_supp hx) _ (reflT_supp hy)
  rwa [← map_sub,LinearIsometryEquiv.norm_map] at hm

#print axioms PairedWords.near_labels
#print axioms PairedWords.near_axis
#print axioms PairedWords.near_pos
#print axioms PairedWords.theta_closed
#print axioms PairedWords.refl_box
#print axioms PairedWords.refl_sep

end PairedWords
end
