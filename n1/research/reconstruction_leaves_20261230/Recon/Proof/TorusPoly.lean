import Recon.Proof.TorusTwist

/-!
# Node 7 of `TorusTranslation`: every polynomial at a moved site of the cover

The covariant differences of the cover commute with every translation of the cover. The transition matrices are diagonal signs in the adjoint
representation, and these signs are multiplicative in the copy of the period (`ysgn_shift`).
-/

noncomputable section
namespace Recon.Torus
open LatticeDag LatticeDag.Split LatticeGap LatticeGap.Xi GoT LatticeMove
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1AdjointAlgebraU01

variable {n : ℕ} [NeZero n]

/-! ## The slots of the cover -/

theorem down_ι (y : Site (2 * n)) (α : Fin 4) (a : Fin 3) :
    Magnetic.down (FreeAlgebra.ι ℂ ((y, α, a) : Slot (2 * n))) = (ysgn y a : ℂ) • FreeAlgebra.ι ℂ ((Magnetic.fold y, α, a) : Slot n) := by
  rw [Magnetic.down, FreeAlgebra.lift_ι_apply, Finset.sum_eq_single a]
  · rw [adjColor_twist, if_pos rfl]
  · intro b _ hb; rw [adjColor_twist, if_neg hb.symm]; simp
  · simp

theorem csub_ι (d : Fin 4 → ℤ) (i : Slot n) : csub d (FreeAlgebra.ι ℂ i) = csgn d i • FreeAlgebra.ι ℂ (cslot d i) := by
  rw [csub, subst, FreeAlgebra.lift_ι_apply]

/-- The gluino at a moved site of the cover. -/
theorem down_shift (d : Fin 4 → ℤ) (i : Slot (2 * n)) :
    Magnetic.down (FreeAlgebra.ι ℂ (cslot d i)) = csub d (Magnetic.down (FreeAlgebra.ι ℂ i)) := by
  obtain ⟨y, α, a⟩ := i
  change Magnetic.down (FreeAlgebra.ι ℂ ((shiftSite d y, α, a) : Slot (2 * n))) = _
  rw [down_ι, down_ι, map_smul, csub_ι, smul_smul, ysgn_shift, fold_shift, Complex.ofReal_mul, csgn_eq]
  rfl

theorem coverShift_move (d : Fin 4 → ℤ) (U : Config n) (μ : Fin 4) (i j : Slot n) :
    Magnetic.coverShift U μ (cslot d i) (cslot d j) = Magnetic.coverShift ((LatticeMove.translate d).cfg U) μ i j := by
  have h : shiftSite d j.1 = advance (shiftSite d i.1) μ ↔ j.1 = advance i.1 μ := by
    have e : advance (shiftSite d i.1) μ = shiftSite d (advance i.1 μ) := ((LatticeMove.translate d).step i.1 μ).symm
    rw [e]; exact (shiftSite d).injective.eq_iff
  simp only [Magnetic.coverShift, cslot, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, h]
  rfl

theorem coverDiffs_move (d : Fin 4 → ℤ) (U : Config n) (ds : List (Fin 4)) (i j : Slot n) :
    Magnetic.coverDiffs U ds (cslot d i) (cslot d j) = Magnetic.coverDiffs ((LatticeMove.translate d).cfg U) ds i j := by
  unfold Magnetic.coverDiffs
  induction ds generalizing i with
  | nil =>
    rw [List.foldr_nil, List.foldr_nil, Matrix.one_apply, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  | cons μ ds ih =>
    rw [List.foldr_cons, List.foldr_cons, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (cslot d)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply, coverShift_move]

theorem lift_cmove (d : Fin 4 → ℤ) (U : Config n) :
    Magnetic.lift (cmove d U) = (LatticeMove.translate d).cfg (Magnetic.lift U) := funext fun l => liftMove n d U l

theorem factor_move (d : Fin 4 → ℤ) (U : Config n) (y : Site (2 * n)) (p : Factor) :
    Magnetic.down (Magnetic.coverFactor (Magnetic.lift U) (shiftSite d y) p) =
      csub d (Magnetic.down (Magnetic.coverFactor (Magnetic.lift (cmove d U)) y p)) := by
  rw [lift_cmove]
  obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
  · simp only [Magnetic.coverFactor, factorAt, AlgHom.commutes, Move.curvature_cfg]
    rw [(LatticeMove.translate d).colorDiffs_cfg (Magnetic.lift U) ds fun y b => (curvatureCoord (Magnetic.lift U) y ρ σ b : ℂ)]
    rfl
  · simp only [Magnetic.coverFactor, row, map_sum, map_smul]
    rw [← Equiv.sum_comp (cslot d)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [down_shift, ← coverDiffs_move]
    rfl

/-- **Node 7.** -/
theorem polyMove : PolyMove := by
  intro n _ d a U y P
  have : Magnetic.polyAt a U (shiftSite d y) = (csub d).comp (Magnetic.polyAt a (cmove d U) y) := by
    refine FreeAlgebra.hom_ext (funext fun p => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, Magnetic.polyAt, FreeAlgebra.lift_ι_apply, map_smul, factor_move]
  rw [this]; rfl

example : PolyMove := polyMove

end Recon.Torus
#print axioms Recon.Torus.polyMove
