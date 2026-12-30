import GoT.Lib.Labels

/-! Nontrivial odd content on the compact local domain. -/

noncomputable section
open GoT GoT.Theory
open scoped InnerProductSpace
namespace PhysicalSector

variable {T : Theory}

theorem odd_label (h : SYM T) :
    T.par (T.lam 1) = -T.lam 1 ∧ T.lam 1 ≠ 0 ∧
    ∃ f : Test, HasCompactSupport f ∧ T.field (T.lam 1) f ≠ 0 := by
  have odd : T.par (T.lam 1) = -T.lam 1 := by
    have q : T.par T.φ = T.φ := (h.φ_scalar _).1
    rw [lam, par_δ h, q]
  have ne : T.lam 1 ≠ 0 := fun e => h.F_ne (by rw [F, e, map_zero, smul_zero])
  refine ⟨odd, ne, ?_⟩
  by_contra! zero
  exact ne (h.field_injective _ zero)

theorem parity_word (h : SYM T) (l : List (T.L × Test)) :
    lo T (-1) ((l.map fun p => T.field p.1 p.2).prod T.Ω) =
      (l.map fun p => T.field (T.par p.1) p.2).prod T.Ω := by
  induction l with
  | nil => exact Subtype.ext (h.vacuum_lor _)
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← Module.End.mul_apply,
      ← mul_assoc, par_field h, mul_assoc, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, ih]

theorem parity_local (h : SYM T) {v : T.U.smooth} (hv : v ∈ T.localVectors) :
    lo T (-1) v ∈ T.localVectors := by
  refine Submodule.span_induction (p := fun w _ => lo T (-1) w ∈ T.localVectors) ?_
    (by change lo T (-1) 0 ∈ T.localVectors; rw [map_zero]; exact T.localVectors.zero_mem) ?_ ?_ hv
  · rintro _ ⟨l,hl,rfl⟩
    rw [parity_word h]
    refine Submodule.subset_span ⟨l.map fun p => (T.par p.1, p.2), ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hl q hq
    · rw [List.map_map]; rfl
  · intro x y _ _ hx hy
    rw [map_add]
    exact T.localVectors.add_mem hx hy
  · intro c x _ hx
    rw [map_smul]
    exact T.localVectors.smul_mem c hx

theorem odd_local (h : SYM T) :
    ∃ v ∈ T.localVectors, v ≠ 0 ∧ lo T (-1) v = -v ∧
      ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 := by
  have sq (v : T.U.smooth) : lo T (-1) (lo T (-1) v) = v := by
    rw [← Module.End.mul_apply, ← lo_mul, neg_mul_neg, one_mul, lo_one, Module.End.one_apply]
  have moves : ∃ w ∈ T.localVectors, lo T (-1) w ≠ w := by
    by_contra! fixed
    have fix (v : T.U.smooth) : lo T (-1) v = v := by
      apply Subtype.ext
      by_contra hz
      let ε := dist (lo T (-1) v : T.H) (v : T.H)
      have he : 0 < ε := dist_pos.mpr hz
      obtain ⟨w, hw, b⟩ := h.cyclic v 0 (ε / 2) (half_pos he)
      rw [PoincareRep.energy, pow_zero, Module.End.one_apply, Submodule.coe_sub,
        ← dist_eq_norm] at b
      have d : dist (lo T (-1) v : T.H) (w : T.H) < ε/2 := by
        have k := (T.U.lor (-1)).isometry.dist_eq (v : T.H) (w : T.H)
        change dist (lo T (-1) v : T.H) (lo T (-1) w : T.H) = _ at k
        rw [fixed w hw] at k
        exact k.trans_lt b
      have z : ε < ε := (dist_triangle (lo T (-1) v : T.H) (w : T.H) (v : T.H)).trans_lt
        (by rw [dist_comm (w : T.H)]; linarith)
      exact (lt_irrefl _) z
    obtain ⟨p, -, f, -, ne⟩ := odd_label h
    have e := par_field h (T.lam 1) f
    have id : lo T (-1) = 1 := LinearMap.ext fix
    rw [id, one_mul, mul_one, p, map_neg, LinearMap.neg_apply] at e
    have z : (2 : ℂ) • T.field (T.lam 1) f = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
    exact ne ((smul_eq_zero.mp z).resolve_left two_ne_zero)
  obtain ⟨w, hw, hn⟩ := moves
  refine ⟨w - lo T (-1) w, T.localVectors.sub_mem hw (parity_local h hw),
    sub_ne_zero.mpr (Ne.symm hn), by rw [map_sub, sq, neg_sub], ?_⟩
  have e := (T.U.lor (-1)).inner_map_map (T.Ω : T.H) (w : T.H)
  rw [h.vacuum_lor] at e
  exact (inner_sub_right _ _ _).trans (sub_eq_zero.mpr e.symm)

#print axioms PhysicalSector.odd_label
#print axioms PhysicalSector.parity_word
#print axioms PhysicalSector.parity_local
#print axioms PhysicalSector.odd_local
end PhysicalSector
