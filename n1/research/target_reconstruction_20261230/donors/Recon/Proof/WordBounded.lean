import Recon.Proof.NearShift

/-! # The node `WordBounded`

`‖[F_t]‖² = S(F_t' F_t) = S(F' F_{2t})` by invariance under translations, and `ReflectionClauses.bounded` bounds the right side. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon

namespace Late


open WordSpaceForm Near

/-- The moved word is unique. -/
theorem moved_eq {y : E4} {l l' : Wd Label} (h : Moved y l l') : l' = shw y l := by
  rw [shw, eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  refine h.imp fun p q hq => Prod.ext hq.1.symm (SchwartzMap.ext fun x => ?_)
  rw [sh_apply, ← hq.2, sub_add_cancel]

theorem shw_positive {t : ℝ} (ht : 0 ≤ t) {F : Wd Label} (pF : Positive F) : Positive (shw (t • e0) F) :=
  ⟨shw_ordered pF.1, fun p hp x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    have := pF.2 r hr _ (sh_support hx)
    rw [PiLp.sub_apply, time_apply] at this; linarith⟩

end Late

open Late Near WordSpaceForm

/-- **The node `WordBounded`.** -/
theorem wordBounded : WordBounded Label := by
  intro S G o ax K F Ft pF m
  obtain ⟨C, hC⟩ := ax.refl.bounded F _ Ft pF (reflected o F) m
  refine ⟨√C, fun t ht => ?_⟩
  have pt := shw_positive ht pF
  have p2 := shw_positive (by linarith : 0 ≤ 2 * t) pF
  have e : rw' o (shw (t • e0) F) ++ shw (t • e0) F = shw (-(t • e0)) (rw' o F ++ shw ((2 * t) • e0) F) := by
    rw [refl_shift, shw, shw, shw, shw, List.map_append, List.map_map]
    congr 2
    funext p
    refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
    simp only [Function.comp_apply, sh_apply]
    congr 1; module
  have i := K.inner_cls _ _ _ pt pt (reflected o (shw (t • e0) F))
  rw [e, val_shift ax _ (ordered_append o pF p2), ← moved_eq (m (2 * t) (by linarith)), inner_self_eq_norm_sq_to_K] at i
  have b := hC (2 * t) (by linarith)
  rw [← i, norm_pow, norm_algebraMap', norm_norm] at b
  rw [moved_eq (m t ht)]
  exact Real.le_sqrt_of_sq_le b

end Recon
