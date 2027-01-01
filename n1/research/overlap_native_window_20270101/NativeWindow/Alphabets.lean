import NativeWindow.Labels

/-! Uniform derivative orders survive a varying projection because each finite alphabet has only finitely many images. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}

def bounded (d : ℕ) (A : Finset Label) :=
  ∀ v ∈ A, v ∈ Label.dim d

theorem finite_height (A : Finset Label) : ∃ b, bounded b A := by
  choose n h using exists_dim
  exact ⟨A.sup n,fun v k => dim_mono (Finset.le_sup k) (h v)⟩

def height (A : Finset Label) := Classical.choose (finite_height A)

theorem low (A : Finset Label) : bounded (height A) A :=
  Classical.choose_spec (finite_height A)

open scoped Classical in
def imageAt (A : Finset Label) (d : ℕ) := A.image (window d)

theorem mem_imageAt : v ∈ imageAt A d ↔ ∃ u ∈ A, window d u = v := by
  classical
  exact Finset.mem_image

theorem image_good (e : Respect D) (h : ∀ v ∈ A, v ∈ D.G) (d : ℕ) :
    ∀ v ∈ imageAt A d, v ∈ D.G := by
  intro v hv
  obtain ⟨u,t,rfl⟩ := mem_imageAt.mp hv
  exact e.1 d _ (h _ t)

theorem image_small (A : Finset Label) (d : ℕ) : bounded d (imageAt A d) := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := mem_imageAt.mp hv
  exact window_dim _ _

def orderCap (r : ℕ → Finset Label → ℕ) (A : Finset Label) : ℕ :=
  (Finset.range (height A + 1)).sup fun d => r d (imageAt A d)

theorem plain_cut {r : ℕ → Finset Label → ℕ}
    (a : Plain tr i A n (orderCap r A) δ M w) (d : ℕ) :
    let j := min d (height A)
    Plain tr i (imageAt A j) n (r j (imageAt A j)) δ M (cut d w) := by
  intro j
  have e : r j (imageAt A j) ≤ orderCap r A :=
    Finset.le_sup (f := fun d => r d (imageAt A d))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))
  refine ⟨by simpa [cut] using a.len,?_,cut_inside a.inside d,?_,cut_sep a.sep d⟩
  · intro p g
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp g
    exact mem_imageAt.mpr ⟨q.1,a.label q h,window_cap (low A _ (a.label q h)) d⟩
  · intro p g k l
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp g
    exact a.norm q h k (l.trans e)

end NativeWindow

#print axioms NativeWindow.finite_height
#print axioms NativeWindow.low
#print axioms NativeWindow.mem_imageAt
#print axioms NativeWindow.image_good
#print axioms NativeWindow.image_small
#print axioms NativeWindow.plain_cut
