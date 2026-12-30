import Recon.Stmt.Vacuum
/-! Lemmas for the nodes of `Stmt/Vacuum.lean`: the norms of a localized charge on the vacuum, translations, the parity of a word. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi

namespace Recon.Vac
variable {T : Theory}

/-- `K(f)* = -K̄(f)` for a real test. -/
theorem adjK (hf : Fields T) {J Jb : T.L} (st : T.star J = -Jb) {f : Test} (re : ∀ x, conj (f x) = f x) (v w : T.U.smooth) :
    ⟪(w : T.H), (T.field J f v : T.H)⟫_ℂ = -⟪(T.field Jb f w : T.H), (v : T.H)⟫_ℂ := by
  rw [hf.field_star J f f (fun x => (re x).symm) v w, st]
  simp [inner_neg_left]

theorem adjKb (hf : Fields T) {J Jb : T.L} (st : T.star J = -Jb) {f : Test} (re : ∀ x, conj (f x) = f x) (v w : T.U.smooth) :
    ⟪(w : T.H), (T.field Jb f v : T.H)⟫_ℂ = -⟪(T.field J f w : T.H), (v : T.H)⟫_ℂ := by
  have h := congrArg conj (adjK hf st re w v)
  rw [inner_conj_symm, map_neg, inner_conj_symm] at h
  rw [h, neg_neg]

/-- The sum of the two norms is minus the vacuum value of the anticommutator, for one and the same test. No `star (star V) = V` is used. -/
theorem norms (hf : Fields T) {J Jb : T.L} (st : T.star J = -Jb) {f : Test} (re : ∀ x, conj (f x) = f x) :
    ⟪(T.field J f T.Ω : T.H), (T.field J f T.Ω : T.H)⟫_ℂ + ⟪(T.field Jb f T.Ω : T.H), (T.field Jb f T.Ω : T.H)⟫_ℂ =
      -ev T (T.field Jb f * T.field J f + T.field J f * T.field Jb f) := by
  have a := adjKb hf st re (T.field J f T.Ω) T.Ω
  have b := adjK hf st re (T.field Jb f T.Ω) T.Ω
  simp only [ev, LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add, inner_add_right, a, b]
  ring

theorem move_field (hf : Fields T) (V : T.L) (y : E4) (f : Test) (v : T.U.smooth) :
    T.U.trans y (T.field V f v) = T.field V (Deriv.tr y f) ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ :=
  hf.field_trans V y f (Deriv.tr y f) (by intro x; simp) v

/-- The vacuum value of two fields does not change when both tests are moved: `ω(V(t_y f) W(t_y g)) = ω(V(f) W(g))`. -/
theorem ev_moved (hf : Fields T) (V W : T.L) (y : E4) (f g : Test) :
    ev T (T.field V (Deriv.tr y f) * T.field W (Deriv.tr y g)) = ev T (T.field V f * T.field W g) := by
  have o : (⟨T.U.trans y (T.Ω : T.H), PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω := Subtype.ext (hf.vacuum_trans y)
  have a := move_field hf W y g T.Ω
  rw [o] at a
  have b := move_field hf V y f (T.field W g T.Ω)
  have c : (⟨T.U.trans y (T.field W g T.Ω : T.H), PoincareRep.trans_mem (T.field W g T.Ω).2 y⟩ : T.U.smooth) = T.field W (Deriv.tr y g) T.Ω := Subtype.ext a
  rw [c] at b
  simp only [ev, Module.End.mul_apply]
  rw [← b]
  conv_lhs => rw [← hf.vacuum_trans y]
  exact LinearIsometryEquiv.inner_map_map _ _ _

/-- The index: `z(k,l) = c(k - l)` where `k` belongs to `J̄`, the operator of the profile. -/
theorem index (hf : Fields T) (J Jb : T.L) (g : Test) (k l : Fin 3 → ℤ) :
    ev T (T.field Jb (Deriv.tr (pt k) g) * T.field J (Deriv.tr (pt l) g)) = ev T (T.field Jb (Deriv.tr (pt (k - l)) g) * T.field J g) := by
  rw [← ev_moved hf Jb J (pt l) (Deriv.tr (pt (k - l)) g) g]
  congr 3
  ext x
  have p : Recon.Vac.pt k = Recon.Vac.pt l + Recon.Vac.pt (k - l) := by
    ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [Recon.Vac.pt]
  simp [p, sub_sub]

/-- `LatticeSum` has `c (l - k)` with `k` outside; the other order is the same sum. -/
theorem order (c : (Fin 3 → ℤ) → ℂ) (n : ℕ) : ∑ k ∈ box n, ∑ l ∈ box n, c (k - l) = ∑ k ∈ box n, ∑ l ∈ box n, c (l - k) := Finset.sum_comm


/-- The parity of the word is what `flipW` sees: the premise of `ChargeVacuum` (anticommutator) and that of `TotalFromCharge` (graded commutator) agree for an odd word. -/
theorem flip {b : Bool} {l : Word T.L} (h : Parity T b l) : wop T (flipW l) = (if b then -1 else 1 : ℂ) • wop T l := by
  induction h with
  | nil => simp [flipW, wop]
  | even e _ ih => simp only [flipW, List.map_cons, wop_cons, e] at ih ⊢; rw [ih, mul_smul_comm]
  | @odd b V g l e _ ih =>
    simp only [flipW, List.map_cons, wop_cons, e] at ih ⊢
    rw [ih, mul_smul_comm]
    refine LinearMap.ext fun v => ?_
    cases b <;> simp only [map_neg, LinearMap.neg_apply, LinearMap.smul_apply, Module.End.mul_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false,
      one_smul, neg_smul, neg_neg]

end Recon.Vac
