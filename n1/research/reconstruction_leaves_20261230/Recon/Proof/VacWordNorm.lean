import Recon.Proof.VacWordNorm1
import Recon.Proof.VacWordNorm2
import Recon.Proof.VacWordNorm3
/-!
# `WordNorm`

The translates of an odd word by the points of `pts s M` anticommute with the adjoints of the others,
so in the sum of the two squares only the diagonal is left.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi

namespace Recon.Vac.WN
variable {T : Theory}

/-- Two families of vectors whose mixed terms cancel. -/
theorem sum_sq {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Y : Finset ι) (a b : ι → H) (K : ℝ)
    (off : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → ⟪a y, a z⟫_ℂ + ⟪b z, b y⟫_ℂ = 0) (diag : ∀ y ∈ Y, ‖a y‖ ^ 2 + ‖b y‖ ^ 2 = K) :
    ‖∑ y ∈ Y, a y‖ ^ 2 + ‖∑ y ∈ Y, b y‖ ^ 2 = K * Y.card := by
  have e : ⟪∑ y ∈ Y, a y, ∑ y ∈ Y, a y⟫_ℂ + ⟪∑ y ∈ Y, b y, ∑ y ∈ Y, b y⟫_ℂ = ((K * Y.card : ℝ) : ℂ) := by
    simp only [sum_inner, inner_sum]
    rw [Finset.sum_comm (f := fun y z => ⟪a z, a y⟫_ℂ), ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun y hy => Finset.sum_eq_single_of_mem y hy fun z hz n => off y hy z hz n.symm,
      Finset.sum_congr rfl (g := fun _ => (K : ℂ)) fun y hy => by
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← diag y hy]; push_cast; rfl]
    simp [mul_comm]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  refine Complex.ofReal_injective (Eq.trans ?_ e)
  push_cast; rfl

/-- The mixed terms of two odd words at spacelike distance cancel. -/
theorem mixed (hF : Fields T) (hL : Locality T) {l l' : Word T.L} (h : Parity T true (adj l)) (h' : Parity T true l')
    (sp : ∀ p ∈ adj l, ∀ q ∈ l', Spacelike p.2 q.2) :
    ⟪(wop T l T.Ω : T.H), (wop T l' T.Ω : T.H)⟫_ℂ + ⟪(wop T (adj l') T.Ω : T.H), (wop T (adj l) T.Ω : T.H)⟫_ℂ = 0 := by
  have a : ⟪(wop T l T.Ω : T.H), (wop T l' T.Ω : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (wop T (adj l) (wop T l' T.Ω) : T.H)⟫_ℂ := by
    rw [← inner_conj_symm, inner_adj hF l, inner_conj_symm]
  rw [a, inner_adj' hF l', ← Module.End.mul_apply, ← Module.End.mul_apply, word_word hL h h' sp]
  simp [sg]

theorem _root_.Recon.Vac.wordNorm : WordNorm := by
  intro T hF hL hS l hc hl
  obtain ⟨ρ, hρ⟩ := word_radius l hc
  obtain ⟨s, hs⟩ := exists_nat_gt (max 0 (4 * ρ))
  have s0 : 0 < s := by exact_mod_cast (le_max_left _ _).trans_lt hs
  have s1 : 4 * ρ < s := (le_max_right _ _).trans_lt hs
  let K : ℝ := ‖(wop T l T.Ω : T.H)‖ ^ 2 + ‖(wop T (adj l) T.Ω : T.H)‖ ^ 2
  refine ⟨max ((2 * s) ^ 3) K, fun y => wop T (adj (move y l)), fun y v w => inner_adj hF _ v w, fun m => ?_⟩
  refine ⟨pts s (m / (2 * s)), (pts_count s0 m).trans (by gcongr; exact le_max_left _ _), ⟨_, zero_mem_pts _ _⟩, fun y hy => pts_size hy, ?_⟩
  rw [sum_sq (pts s (m / (2 * s))) (fun y => (wop T (move y l) T.Ω : T.H)) (fun y => (wop T (adj (move y l)) T.Ω : T.H)) K]
  · gcongr; exact le_max_right _ _
  · intro y hy z hz n
    refine mixed hF hL (parity_adj hS (parity_move hl y)) (parity_move hl z) ?_
    rw [adj_move]
    intro p hp q hq
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact pts_far s1 (adj_support hρ p' hp') (hρ q' hq') hy hz n
  · intro y _
    simp only [K, adj_move, norm_move hF]

example : WordNorm := wordNorm

end Recon.Vac.WN
