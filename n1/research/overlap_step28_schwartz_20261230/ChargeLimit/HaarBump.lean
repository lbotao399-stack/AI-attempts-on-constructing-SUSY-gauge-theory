import ChargeLimit.HaarCore

/-! A compactly supported averaging function and the exact support relations for translated tests. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

namespace Regular.Core
variable {P : Regular E} (D : P.Core) {f : Links E → ℝ}

def k (v : Space E) := max (D.d - ‖v‖) 0

lemma cont : Continuous D.k := (continuous_const.sub continuous_norm).max continuous_const

lemma where_k (hv : D.k v ≠ 0) : v ∈ closedBall (0:Space E) D.d := by
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  exact hv (max_eq_right (sub_nonpos.mpr h.le))

lemma compact : HasCompactSupport D.k :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 D.d) fun _ => D.where_k

def normal := ∫ v, D.k v

lemma normal_pos : 0 < D.normal := by
  apply integral_pos_of_integrable_nonneg_nonzero (x:=0) D.cont
    (D.cont.integrable_of_hasCompactSupport D.compact) (fun _ => le_max_right _ _)
  simp [k,max_eq_left D.pos.le,D.pos.ne']

def Local (f : Links E → ℝ) := ∀ y, f y ≠ 0 → y ∈ closedBall (1:Links E) D.d

def test (f : Links E → ℝ) (x : Links E) (v : Space E) := D.k v * f (x * put v)

lemma inward (hf : D.Local f) (h : D.test f x v ≠ 0) : x ∈ P.S ∧ v ∈ shift x '' P.U := by
  obtain ⟨hv,hy⟩ := mul_ne_zero_iff.mp h
  have h1 := D.where_k hv
  have h2 := hf _ hy
  refine ⟨by simpa using D.restrict _ h2 v h1,?_⟩
  obtain ⟨ht,he⟩ := D.cover _ h2
  exact ⟨_,ht,by rw [shift,he,inv_mul_cancel_left,P.read v (closedBall_subset_closedBall D.le h1)]⟩

end Regular.Core

end ChargeLimit.LocalHaar
