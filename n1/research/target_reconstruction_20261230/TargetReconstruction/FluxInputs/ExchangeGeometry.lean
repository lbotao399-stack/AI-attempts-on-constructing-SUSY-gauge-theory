import TargetReconstruction.Reconstruction.Coordinates
import Recon.Proof.SwapCompact
import Recon.Proof.WedgeExchange

namespace TargetReconstruction.Flux.Exchange
open Complex Paper Donor Recon
noncomputable section

variable {k : ℕ}

/-- Every increasing pair has a forward imaginary difference in the donor coordinates. -/
theorem pair {z : Fin k → Fin 4 → ℂ} (hz : z ∈ Paper.tube k)
    (i j : Fin k) (ij : i < j) :
    Wedge.Fwd fun μ => toOldC (z j) μ - toOldC (z i) μ := by
  obtain ⟨ht, hs⟩ := hz i j ij
  simp [lorentzForm, metric, Fin.sum_univ_four] at hs
  simp [Wedge.Fwd, Fin.sum_univ_three]
  constructor
  · simp only [sub_im] at ht
    linarith
  · linarith

/-- The coordinate map takes the target tube to the donor tube. -/
theorem tube_map {z : Fin k → Fin 4 → ℂ} (hz : z ∈ Paper.tube k) :
    (fun j => toOldC (z j)) ∈ LatticeGap.tube k :=
  fun i j ij => pair hz i j (Fin.lt_def.mpr (by omega))

/-- The complex coordinate change restricts to the real one. -/
theorem real_map (x : Space) :
    toOldC (fun μ => (x μ : ℂ)) = fun μ => (toOld x μ : ℂ) := by
  funext μ
  fin_cases μ <;> simp

/-- The tuple consists of the inserted point and the old points in donor coordinates. -/
def insert (i : Fin k) (q : (Fin k → Fin 4 → ℂ) × (Fin 4 → ℂ)) (j : Fin (k+1)) :=
  toOldC (i.castSucc.insertNth (α := fun _ => Fin 4 → ℂ) q.2 q.1 j)

/-- The map inserting a point and changing coordinates is holomorphic. -/
theorem insert_diff (i : Fin k) : Differentiable ℂ (insert i) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  rcases Fin.eq_self_or_eq_succAbove i.castSucc j with rfl | ⟨a, rfl⟩ <;>
    fin_cases μ <;> simp [insert] <;> fun_prop

/-- Inserting a real point preserves the cone condition for every other adjacent pair. -/
theorem other_pairs (i : Fin k) {p : Fin k → Fin 4 → ℂ} (hp : p ∈ Paper.tube k)
    (x y : Space) (hy : p i = fun μ => (y μ : ℂ))
    (a b : Fin (k+1)) (ab : a.val + 1 = b.val) (ne : a ≠ i.castSucc) :
    Wedge.Fwd fun μ => insert i (p, fun ν => (x ν : ℂ)) b μ -
      insert i (p, fun ν => (x ν : ℂ)) a μ := by
  rcases Fin.eq_self_or_eq_succAbove i.castSucc a with rfl | ⟨a, rfl⟩
  · contradiction
  rcases Fin.eq_self_or_eq_succAbove i.castSucc b with rfl | ⟨b, rfl⟩
  · have ai : a < i := Fin.castSucc_lt_castSucc_iff.mp
      ((Fin.succAbove_lt_iff_castSucc_lt _ _).mp (Fin.lt_def.mpr (Nat.le_of_eq ab)))
    have h := pair hp a i ai
    rw [hy, real_map] at h
    simpa only [insert, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, real_map,
      Wedge.Fwd, sub_im, ofReal_im] using h
  · have lt : a < b := (Fin.strictMono_succAbove i.castSucc).lt_iff_lt.mp
      (Fin.lt_def.mpr (Nat.le_of_eq ab))
    simpa only [insert, Fin.insertNth_apply_succAbove] using pair hp a b lt

/-- The spacelike real pair determines a wedge for the whole configuration. -/
theorem at_wedge (i : Fin k) {p : Fin k → Fin 4 → ℂ} (hp : p ∈ Paper.tube k)
    (x y : Space) (hy : p i = fun μ => (y μ : ℂ)) (hxy : lorentzForm (x-y) (x-y) < 0) :
    ∃ e : Fin 3 → ℝ, ∑ s, e s ^ 2 = 1 ∧
      insert i (p, fun μ => (x μ : ℂ)) ∈ atWedge e i.castSucc i.succ := by
  change lorentzForm (x-y : Space) (x-y : Space) < 0 at hxy
  rw [lorentzForm_self_toOld, map_sub, sub_neg, PiLp.sub_apply] at hxy
  obtain ⟨e, he, U, V, _, _, hx, hy', h⟩ := exists_wedge hxy
  refine ⟨e, he, other_pairs i hp x y hy, ?_⟩
  have next : i.castSucc.insertNth (α := fun _ => Fin 4 → ℂ) (fun μ => (x μ : ℂ)) p i.succ =
      p i := by
    simpa only [Fin.succAbove_castSucc_self] using Fin.insertNth_apply_succAbove
      (α := fun _ => Fin 4 → ℂ) i.castSucc (fun μ => (x μ : ℂ)) p i
  simp only [insert, Fin.insertNth_apply_same, next, hy, real_map, sub_im, sub_re,
    ofReal_im, ofReal_re, sub_zero]
  exact ⟨fun _ => trivial, h _ hx _ hy'⟩

end
end TargetReconstruction.Flux.Exchange
