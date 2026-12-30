import Recon.Proof.VacTools
/-! For `WordNorm`: the adjoint of a word, its parity, and the translates of both. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi

namespace Recon.Vac.WN
variable {T : Theory}

/-- The adjoint word: starred labels and conjugate tests in reversed order. -/
def adj (l : Word T.L) : Word T.L := (l.map fun p => (T.star p.1, FieldNodes.cj p.2)).reverse

theorem adj_cons (p : T.L × Test) (l : Word T.L) : adj (p :: l) = adj l ++ [(T.star p.1, FieldNodes.cj p.2)] := by simp [adj]

theorem inner_adj (h : Fields T) (l : Word T.L) : ∀ v w : T.U.smooth, ⟪(w : T.H), (wop T l v : T.H)⟫_ℂ = ⟪(wop T (adj l) w : T.H), (v : T.H)⟫_ℂ := by
  induction l with
  | nil => intro v w; simp [adj, wop]
  | cons p l ih =>
    intro v w
    rw [adj_cons, wop_cons, wop_append, Module.End.mul_apply, Module.End.mul_apply, h.field_star p.1 p.2 _ (FieldNodes.cj_apply p.2), ih]
    simp [wop]

theorem inner_adj' (h : Fields T) (l : Word T.L) (v w : T.U.smooth) :
    ⟪(wop T (adj l) w : T.H), (v : T.H)⟫_ℂ = ⟪(w : T.H), (wop T l v : T.H)⟫_ℂ := (inner_adj h l v w).symm

theorem parity_append {b c : Bool} {l l' : Word T.L} (h : Parity T b l) (h' : Parity T c l') : Parity T (xor b c) (l ++ l') := by
  induction h with
  | nil => simpa using h'
  | even e _ ih => exact .even e ih
  | @odd b V g l e _ ih =>
    have := Parity.odd (g := g) e ih
    cases b <;> cases c <;> exact this

theorem parity_adj (sp : StarPar T) {b : Bool} {l : Word T.L} (h : Parity T b l) : Parity T b (adj l) := by
  induction h with
  | nil => exact .nil
  | @even b V g l e _ ih =>
    rw [adj_cons]
    have := parity_append ih (Parity.even (g := FieldNodes.cj g) (by rw [sp, e]) .nil : Parity T false [(T.star V, FieldNodes.cj g)])
    simpa using this
  | @odd b V g l e _ ih =>
    rw [adj_cons]
    have := parity_append ih (Parity.odd (g := FieldNodes.cj g) (by rw [sp, e, map_neg]) .nil : Parity T true [(T.star V, FieldNodes.cj g)])
    simpa using this

theorem parity_move {b : Bool} {l : Word T.L} (h : Parity T b l) (y : E4) : Parity T b (move y l) := by
  induction h with
  | nil => exact .nil
  | even e _ ih => exact .even e ih
  | odd e _ ih => exact .odd e ih

theorem adj_move (y : E4) (l : Word T.L) : adj (move y l) = move y (adj l) := by
  simp only [adj, move, List.map_reverse, List.map_map]
  congr 2

/-- A moved word on the vacuum is the moved vector. -/
theorem wop_move (h : Fields T) (y : E4) (l : Word T.L) : (wop T (move y l) T.Ω : T.H) = T.U.trans y (wop T l T.Ω) := by
  induction l with
  | nil => exact (h.vacuum_trans y).symm
  | cons p l ih =>
    have e : wop T (move y l) T.Ω = ⟨T.U.trans y (wop T l T.Ω), PoincareRep.trans_mem (wop T l T.Ω).2 y⟩ := Subtype.ext ih
    rw [move, List.map_cons, wop_cons, wop_cons, Module.End.mul_apply, Module.End.mul_apply, move_field h, ← e]
    rfl

theorem norm_move (h : Fields T) (y : E4) (l : Word T.L) : ‖(wop T (move y l) T.Ω : T.H)‖ = ‖(wop T l T.Ω : T.H)‖ := by
  rw [wop_move h, LinearIsometryEquiv.norm_map]

theorem adj_support {l : Word T.L} {S : Set E4} (h : ∀ p ∈ l, tsupport p.2 ⊆ S) : ∀ p ∈ adj l, tsupport p.2 ⊆ S := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
  refine Set.Subset.trans (closure_mono fun x hx => ?_) (h q hq)
  intro e
  exact hx (by change conj (q.2 x) = 0; rw [e, map_zero])

/-- One radius for all tests of a word. -/
theorem word_radius (l : Word T.L) (h : ∀ p ∈ l, HasCompactSupport p.2) : ∃ ρ : ℝ, ∀ p ∈ l, tsupport p.2 ⊆ {x | ∀ μ, |x μ| ≤ ρ} := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons p l ih =>
    obtain ⟨ρ, a⟩ := ih fun q hq => h q (by simp [hq])
    obtain ⟨r, b⟩ := (h p (by simp)).isCompact.isBounded.exists_norm_le
    refine ⟨max ρ r, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact fun x hx μ => ((PiLp.norm_apply_le x μ).trans (b x hx)).trans (le_max_right _ _)
    · exact fun x hx μ => (a q hq hx μ).trans (le_max_left _ _)

end Recon.Vac.WN
