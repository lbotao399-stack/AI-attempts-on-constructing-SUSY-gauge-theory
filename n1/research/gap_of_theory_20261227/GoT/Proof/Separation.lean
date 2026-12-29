import GoT.Compat
import GoT.Lib.Shrink
import GoT.Stmt.PointField
import GoT.Stmt.Separation

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- `Separation` needs `PointField` only: a form that is a constant has a static label. -/
theorem Proof.Separation (PF : Stmt.PointField) : Stmt.Separation := by
  classical
  intro T h n ℓ hℓ
  choose N C Φ bd ct using PF T h
  have at0 (V) (w v : T.U.smooth) (e : ℕ → Test) (he : ShrinksTo 0 e) :
      Tendsto (fun j => ⟪(w : T.H), (T.field V (e j) v : T.H)⟫_ℂ) atTop (𝓝 (Φ V w v)) := by
    have := shrink_lim he (ct V w v).1
    simp only [← (ct V w v).2] at this
    have m : ∀ u : T.U.smooth, T.U.move (-0) u = u := fun u => by
      apply Subtype.ext
      change T.U.trans (-0) (u : T.H) = u
      have := T.U.trans_add 0 0 (u : T.H)
      rw [add_zero] at this
      rw [neg_zero]; exact (T.U.trans 0).injective this.symm
    simpa only [m] using this
  obtain ⟨e0, he0⟩ := exists_shrinks 0
  haveI := h.dim_finite n
  -- the functional `(c, V) ↦ ⟪w, (c + φ_V(0)) v⟫`
  let f (p : T.U.smooth × T.U.smooth) : Module.Dual ℂ (ℂ × T.dim n) :=
    { toFun := fun q => q.1 * ⟪(p.1 : T.H), (p.2 : T.H)⟫_ℂ + Φ q.2 p.1 p.2
      map_add' := fun q q' => by
        have a := at0 (q.2 + q'.2 : T.dim n) p.1 p.2 e0 he0
        have b := (at0 q.2 p.1 p.2 e0 he0).add (at0 q'.2 p.1 p.2 e0 he0)
        have : Φ (q.2 + q'.2 : T.dim n) p.1 p.2 = Φ q.2 p.1 p.2 + Φ q'.2 p.1 p.2 := by
          refine tendsto_nhds_unique a (b.congr fun j => ?_)
          simp
        simp only [Prod.fst_add, Prod.snd_add, this]; ring
      map_smul' := fun r q => by
        have a := at0 (r • q.2 : T.dim n) p.1 p.2 e0 he0
        have b := (at0 q.2 p.1 p.2 e0 he0).const_mul r
        have : Φ (r • q.2 : T.dim n) p.1 p.2 = r * Φ q.2 p.1 p.2 := by
          refine tendsto_nhds_unique a (b.congr fun j => ?_)
          simp
        simp only [Prod.smul_fst, Prod.smul_snd, this, smul_eq_mul, RingHom.id_apply]; ring }
  let L : Module.Dual ℂ (ℂ × T.dim n) := (ℓ ∘ₗ (T.dim n).subtype) ∘ₗ LinearMap.snd ℂ ℂ _
  have hL : L ∈ Submodule.span ℂ (Set.range f) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range f)),
      Submodule.mem_dualAnnihilator]
    rintro ⟨c, V⟩ hq
    have z (w v : T.U.smooth) : Φ V w v = -(c * ⟪(w : T.H), (v : T.H)⟫_ℂ) := by
      have := (Submodule.mem_dualCoannihilator _).mp hq (f (w, v)) (Submodule.subset_span ⟨_, rfl⟩)
      exact eq_neg_of_add_eq_zero_right this
    refine hℓ V fun μ => h.field_injective _ fun g _ => ?_
    let g' : Test := LineDeriv.lineDerivOp (EuclideanSpace.single μ (1 : ℝ) : E4) g
    have hg' (x) : g' x = fderiv ℝ g x (EuclideanSpace.single μ 1) :=
      SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
    have f0 : T.field V g' = 0 := by
      refine LinearMap.ext fun v => Subtype.ext (inner_self_eq_zero (𝕜 := ℂ).mp ?_)
      have k (u : T.U.smooth) : ⟪(u : T.H), (T.field V g' v : T.H)⟫_ℂ = 0 := by
        rw [(ct V u v).2 g']
        have : ∀ x, ⟪(T.U.move (-x) u : T.H), (T.U.move (-x) v : T.H)⟫_ℂ = ⟪(u : T.H), (v : T.H)⟫_ℂ :=
          fun x => (T.U.trans (-x)).inner_map_map _ _
        simp only [z, this, MeasureTheory.integral_mul_const, integral_der g g' _ hg', zero_mul]
      exact k _
    rw [h.field_der V μ g g' hg', f0, smul_zero]
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hL
  refine ⟨a.support, ∑ p ∈ a.support, ‖a p‖, fun V hV c b e he hb => ?_⟩
  have val : ℓ V = ∑ p ∈ a.support, a p * f p (c, ⟨V, hV⟩) := by
    have := congrArg (fun g : Module.Dual ℂ (ℂ × T.dim n) => g (c, ⟨V, hV⟩)) ha
    simpa [Finsupp.sum, L, LinearMap.sum_apply] using this.symm
  rw [val, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have lim := ((at0 V p.1 p.2 e he).const_add (c * ⟪(p.1 : T.H), (p.2 : T.H)⟫_ℂ)).norm
  refine le_of_tendsto lim ((hb p hp).mono fun j hj => ?_)
  simpa [inner_add_right, inner_smul_right] using hj

end GoT
