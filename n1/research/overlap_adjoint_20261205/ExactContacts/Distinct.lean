import ExactContacts.CoverGeometry
import LatticeGap.Xi.Nodes

/-! # Separated test functions cannot meet at a folded site -/

noncomputable section
open GoT LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01

namespace ExactContacts.Marked
variable {P : Programme} (X : Auxiliary P) {N : ℕ}

theorem multiple {n : ℕ} {x y : Fin (2*n)} (e : x.val % n = y.val % n) :
    ∃ k : ℤ, (x.val : ℝ) = y.val + (n : ℝ) * k := by
  rcases Cover.residue x with s | s <;> rcases Cover.residue y with t | t
  · exact ⟨0,by simp [show x.val = y.val by omega]⟩
  · refine ⟨-1,?_⟩
    have v : (x.val : ℝ) + n = y.val := by exact_mod_cast (show x.val + n = y.val by omega)
    push_cast
    linarith
  · exact ⟨1,by simp [show x.val = y.val + n by omega]⟩
  exact ⟨0,by simp [show x.val = y.val by omega]⟩

theorem distinct {x y : Site (2*X.size N)} (h : Apart X.d (X.pos N x) (X.pos N y)) :
    Magnetic.fold x ≠ Magnetic.fold y := by
  intro e
  have q (μ : Fin 4) :
      (coord x (μ-1)).val % X.size N = (coord y (μ-1)).val % X.size N := by
    rw [← Cover.fold_val,← Cover.fold_val,e]
  choose k t using fun μ => multiple (q μ)
  obtain ⟨μ,s⟩ := h k
  apply s
  change P.tr.a N * ((coord x (μ-1)).val - (X.size N : ℝ)) =
    P.tr.a N * ((coord y (μ-1)).val - (X.size N : ℝ)) + X.d * (k μ : ℝ)
  rw [t,← X.lattice_side N]
  unfold Auxiliary.size
  ring

theorem supports {f g : Test} (h : SepP X.d [f,g]) {x y : Site (2*X.size N)}
    (a : f (X.pos N x) ≠ 0) (b : g (X.pos N y) ≠ 0) :
    Magnetic.fold x ≠ Magnetic.fold y :=
  distinct X ((List.pairwise_cons.mp h.2).1 g (List.mem_cons_self ..)
    _ (subset_tsupport f a) _ (subset_tsupport g b))

end ExactContacts.Marked
