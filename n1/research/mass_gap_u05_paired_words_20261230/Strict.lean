import PairedWords.Translation

/-! Strict halves of the continuum test box and the margins of a reflected concatenation. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {k : ℕ}

variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q : Word} {A : Set Label}

def Strict (tr : Trajectory) (i : ℕ) (μ : Fin 4) (δ : ℝ) (A : Set Label) (w : Word) : Prop :=
  (∀ p ∈ w, p.1 ∈ A) ∧ Inside tr i δ w ∧ (∀ p ∈ w, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧
    w.Pairwise (Sep δ)

def doubled (D : Notes tr) (μ : Fin 4) (p q : Word) : Word :=
  reflW D.θ μ p ++ q

theorem doubled_labels (hp : Strict tr i μ δ A p) (hq : Strict tr i μ δ A q)
    (ht : ∀ V ∈ A, D.θ μ V ∈ A) :
    ∀ z ∈ doubled D μ p q, z.1 ∈ A := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    exact ht _ (hp.1 x hx)
  · exact hq.1 z h

theorem doubled_inside (hp : Strict tr i μ δ A p) (hq : Strict tr i μ δ A q) :
    Inside tr i δ (doubled D μ p q) := by
  intro z hz x hx ν
  rcases List.mem_append.mp hz with h | h
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    have hm := hp.2.1 r hr _ (reflT_supp hx) ν
    rw [flip_apply] at hm
    split at hm <;> simpa using hm
  · exact hq.2.1 z h x hx ν

theorem doubled_separated (hδ : 0 < δ) (hp : Strict tr i μ δ A p)
    (hq : Strict tr i μ δ A q) :
    (doubled D μ p q).Pairwise (Sep δ) := by
  refine List.pairwise_append.mpr ⟨?_,hq.2.2.2,?_⟩
  · rw [reflW,List.pairwise_reverse,List.pairwise_map]
    refine hp.2.2.2.imp fun {u v} e x hx y hy => ?_
    have h := e.symm _ (reflT_supp hx) _ (reflT_supp hy)
    rwa [← map_sub,LinearIsometryEquiv.norm_map] at h
  · intro u hu v hv x hx y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
    have h := hp.2.2.1 r hr _ (reflT_supp hx)
    rw [flip_apply,if_pos rfl] at h
    have h1 := PiLp.norm_apply_le (x-y) μ
    change ‖x μ - y μ‖ ≤ _ at h1
    rw [Real.norm_eq_abs] at h1
    linarith [neg_le_abs (x μ - y μ),hq.2.2.1 v hv y hy]

#print axioms PairedWords.Strict
#print axioms PairedWords.doubled
#print axioms PairedWords.doubled_labels
#print axioms PairedWords.doubled_inside
#print axioms PairedWords.doubled_separated

end PairedWords
end
