import Recon.Proof.SortTools

/-!
# The node `Euler`: `vf 1 1` is minus the undotted weight
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- `i (j + 1) - (i + 1) j = i - j`, and the exponents do not change. -/
theorem vfS_eval (l : Name) : vfS 1 1 l.poly = (-nlw l : ℂ) • l.poly := by
  let m : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim l.2.2.1 l.2.2.2)
  have e : l.poly = MvPolynomial.basisMonomials (Fin 2 ⊕ Fin 2) ℂ m := by
    rw [MvPolynomial.coe_basisMonomials]; beta_reduce
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]; simp [m, Name.poly]
  rw [vfS, e, Basis.constr_basis, ← e]
  simp only [m, Finsupp.equivFunOnFinite_symm_apply_toFun, Sum.elim_inl, Sum.elim_inr, Nat.descFactorial_one,
    Nat.add_sub_cancel, Name.poly, Fin.prod_univ_two]
  congr 1
  · simp [nlw]; ring
  · rw [show l.2.2.2 1 + 2 - 1 - 1 = l.2.2.2 1 by omega]; ring

theorem vf_euler (l : Name) : vf 1 1 l.letter = (-nlw l : ℂ) • l.letter := by
  have h := vfS_eval l
  obtain ⟨t, c, a⟩ := l
  fin_cases t
  · change vf 1 1 (lam c _) = _ • lam c _; rw [vf_lam, ← lam_smul]; exact congrArg _ h
  · change vf 1 1 (lamb c _) = _ • lamb c _; rw [vf_lamb, ← lamb_smul]; exact congrArg _ h
  · change vf 1 1 (Ff c _) = _ • Ff c _; rw [vf_Ff, ← Ff_smul]; exact congrArg _ h
  · change vf 1 1 (Fbar c _) = _ • Fbar c _; rw [vf_Fbar, ← Fbar_smul]; exact congrArg _ h

theorem vf_word (L : List Name) : vf 1 1 (word L) = (-lws L : ℂ) • word L := by
  induction L with
  | nil => simp [word, lws, (isDer_vf 1 1).one]
  | cons a L ih =>
    have e : word (a :: L) = a.letter * word L := by simp [word]
    rw [e, vf_mul, ih, vf_euler, mul_smul_comm, smul_mul_assoc, ← add_smul]
    congr 1; simp [lws]

/-- **The node `Euler`.** -/
theorem euler : Euler := fun j x h => by
  refine (Submodule.span_le (p := LinearMap.eqLocus (vf 1 1) ((-j : ℂ) • .id))).2 ?_ (select_lw (all_words x) h)
  rintro _ ⟨L, ⟨-, rfl⟩, rfl⟩
  exact vf_word L

example : Euler := euler

end Recon.Free

#print axioms Recon.Free.euler
