import LatticeDag.Neutral.Port
import LatticeDag.SectorNodes
import LatticeDag.Ring
import WardProof.MeanCoefficient
import WardProof.UnitaryDense
import GoT.Lib.Shrink

/-! Labels: the invariant part. Forms: the field at a point, separation of labels by local vectors, the charge of the coefficient. -/

noncomputable section

open scoped ComplexConjugate SchwartzMap InnerProductSpace Topology
open Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi MeasureTheory
open LatticeDag LatticeDag.Ring LatticeDag.Sectors

namespace LatticeDag.NeutralExp

variable {T : Theory}

/-! ## Labels -/

/-- The projection to the invariant labels. -/
theorem scalarPart (h : Base T) : ∃ p : Module.End ℂ T.L,
    (∀ V (ℓ : T.L →ₗ[ℂ] ℂ), ℓ (p V) = UnitaryMean.m fun g => ℓ (T.rot g V)) ∧
    (∀ g V, p (T.rot g V) = p V) ∧ (∀ g V, T.rot g (p V) = p V) ∧
    (∀ V, (∀ g, T.rot g V = V) → p V = V) ∧ ∀ n, ∀ V ∈ T.dim n, p V ∈ T.dim n := by
  obtain ⟨p, hp, pd⟩ := Avg.average h (fun V g => T.rot g V) (fun V W g => map_add _ _ _) (fun c V g => map_smul _ _ _)
      (fun V => (h.dim_top V).imp fun n hn g => h.rot_dim _ _ _ hn) (Avg.rot_pol h)
  have D := WardProof.UnitaryDense
  refine ⟨p, hp, fun g V => dual_ext fun ℓ => ?_, fun g V => dual_ext fun ℓ => ?_, fun V hV => dual_ext fun ℓ => ?_,
      fun n V hV => pd V n fun g => h.rot_dim _ _ _ hV⟩
  · refine UnitaryMean.dense D (f' := fun _ => ℓ (p V)) (Avg.rot_pol h V (ℓ ∘ₗ p)) (UnitaryMean.Pol.const _) (fun g a b => ?_) g
    change ℓ (p (T.rot g V)) = ℓ (p V)
    rw [hp, hp]
    simp only [← UnitaryMean.rot_mul]
    exact UnitaryMean.m_right (fun x => ℓ (T.rot x V)) g a b
  · refine UnitaryMean.dense D (f' := fun _ => ℓ (p V)) (Avg.rot_pol h (p V) ℓ) (UnitaryMean.Pol.const _) (fun g a b => ?_) g
    change (ℓ ∘ₗ T.rot g) (p V) = ℓ (p V)
    rw [hp, hp]
    simp only [LinearMap.comp_apply, ← UnitaryMean.rot_mul]
    exact UnitaryMean.m_left (fun x => ℓ (T.rot x V)) g a b
  · rw [hp]; simp only [hV, UnitaryMean.m_const]

/-- A label minus its invariant part is a sum of `rot g W - W`. -/
theorem sub_scalar {p : Module.End ℂ T.L} (hp : ∀ V (ℓ : T.L →ₗ[ℂ] ℂ), ℓ (p V) = UnitaryMean.m fun g => ℓ (T.rot g V)) (V : T.L) :
    V - p V ∈ T.nonscalar := by
  refine WardProof.MeanCoefficient.mem_of_dual _ fun ℓ hℓ => ?_
  have k (g) : ℓ (T.rot g V) = ℓ V := by
    rw [← sub_eq_zero, ← map_sub]
    exact hℓ _ (Submodule.subset_span ⟨g, V, rfl⟩)
  rw [map_sub, hp]; simp only [k, UnitaryMean.m_const, sub_self]

/-- The charge commutes with the invariant part. -/
theorem ch_scalar {p ch : Module.End ℂ T.L} (hp : ∀ V (ℓ : T.L →ₗ[ℂ] ℂ), ℓ (p V) = UnitaryMean.m fun g => ℓ (T.rot g V))
    (hc : ∀ g V, ch (T.rot g V) = T.rot g (ch V)) (V : T.L) : ch (p V) = p (ch V) := by
  refine dual_ext fun ℓ => ?_
  rw [hp, ← LinearMap.comp_apply, hp]
  simp only [LinearMap.comp_apply, hc]

/-! ## The field at a point -/

theorem w0 (T : Theory) (l : Word T.L) : word (whole T) l = (l.map fun p => T.field p.1 p.2).prod T.Ω := rfl

theorem forms (h : Base T) : ∃ (N : T.L → ℕ) (C : T.L → ℝ) (Φ : T.L →ₗ[ℂ] T.U.smooth → T.U.smooth → ℂ),
    (∀ V w v, ‖Φ V w v‖ ≤ C V * ‖(T.U.energy (N V) w : T.H)‖ * ‖(T.U.energy (N V) v : T.H)‖) ∧
    (∀ V, IsPoint T V (Φ V)) ∧
    ∀ V, (∀ l l' : Word T.L, (∀ p ∈ l, HasCompactSupport p.2) → (∀ p ∈ l', HasCompactSupport p.2) →
      Φ V (word (whole T) l) (word (whole T) l') = 0) → V = 0 := by
  choose N C Φ bd ct using Pt.pointField h
  have at0 (V) : IsPoint T V fun w v => Φ V w v := by
    intro e he v w
    have := shrink_lim he (ct V w v).1
    simp only [← (ct V w v).2] at this
    have m : ∀ u : T.U.smooth, T.U.move (-0) u = u := fun u => by
      apply Subtype.ext
      change T.U.trans (-0) (u : T.H) = u
      rw [neg_zero]; exact Move.trans_zero T.U _
    simpa only [m] using this
  obtain ⟨e0, he0⟩ := exists_shrinks 0
  refine ⟨N, C, ⟨⟨fun V w v => Φ V w v, fun V W => ?_⟩, fun c V => ?_⟩, bd, at0, fun V hV => ?_⟩
  · funext w v
    refine tendsto_nhds_unique (at0 (V + W) e0 he0 v w) (((at0 V e0 he0 v w).add (at0 W e0 he0 v w)).congr fun j => ?_)
    simp
  · funext w v
    refine tendsto_nhds_unique (at0 (c • V) e0 he0 v w) (((at0 V e0 he0 v w).const_mul c).congr fun j => ?_)
    simp
  · change ∀ l l' : Word T.L, _ → _ → Φ V _ _ = 0 at hV
    have s1 : ∀ w ∈ T.localVectors, ∀ v ∈ T.localVectors, Φ V w v = 0 := by
      intro w hw v hv
      refine Submodule.span_induction (p := fun w _ => Φ V w v = 0) ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hw
      · rintro _ ⟨l, hl, rfl⟩
        refine Submodule.span_induction (p := fun v _ => Φ V _ v = 0) ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hv
        · rintro _ ⟨l', hl', rfl⟩
          exact hV l l' hl hl'
        · beta_reduce at *; rw [map_add, ha, hb, add_zero]
        · beta_reduce at *; rw [map_smul, ha, smul_zero]
      · beta_reduce at *; rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      · beta_reduce at *; rw [map_smulₛₗ, LinearMap.smul_apply, ha, smul_zero]
    have small {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (k : ∀ s > 0, x ≤ a * s) : x = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun s s0 => ?_) hx
      have := k (s / (a + 1)) (by positivity)
      refine this.trans ?_
      rw [zero_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have bd' (w v) : ‖Φ V w v‖ ≤ |C V| * ‖(T.U.energy (N V) w : T.H)‖ * ‖(T.U.energy (N V) v : T.H)‖ :=
      (bd V w v).trans (by gcongr; exact le_abs_self _)
    have s2 : ∀ w ∈ T.localVectors, ∀ v, Φ V w v = 0 := by
      intro w hw v
      refine norm_eq_zero.mp (small (norm_nonneg _) (a := |C V| * ‖(T.U.energy (N V) w : T.H)‖) (by positivity) fun s s0 => ?_)
      obtain ⟨v', hv', b⟩ := h.cyclic v (N V) s s0
      have : Φ V w v = Φ V w (v - v') := by rw [map_sub, s1 w hw v' hv', sub_zero]
      rw [this]
      exact (bd' _ _).trans (by gcongr)
    have s3 : ∀ w v, Φ V w v = 0 := by
      intro w v
      refine norm_eq_zero.mp (small (norm_nonneg _) (a := |C V| * ‖(T.U.energy (N V) v : T.H)‖) (by positivity) fun s s0 => ?_)
      obtain ⟨w', hw', b⟩ := h.cyclic w (N V) s s0
      have : Φ V w v = Φ V (w - w') v := by rw [map_sub, LinearMap.sub_apply, s2 w' hw' v, sub_zero]
      rw [this]
      refine (bd' _ _).trans ?_
      rw [mul_right_comm]
      gcongr
    refine h.field_injective V fun f _ => LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
    rw [(ct V w v).2 f]
    simp [s3]

/-- Conjugation of labels is an involution, because a label with zero field is zero. -/
theorem star_star (h : Base T) (V : T.L) : T.star (T.star V) = V := by
  rw [← sub_eq_zero]
  refine h.field_injective _ fun f _ => LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  have a := h.field_star V f (Deriv.cj f) (fun x => rfl) v w
  have b := h.field_star (T.star V) (Deriv.cj f) f (fun x => (conj_conj (f x)).symm) w v
  have c : ⟪(w : T.H), (T.field (T.star (T.star V)) f v : T.H)⟫_ℂ = ⟪(w : T.H), (T.field V f v : T.H)⟫_ℂ := by
    rw [a, ← inner_conj_symm, ← b, inner_conj_symm]
  simp only [map_sub, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_right, c, sub_self]
  simp

theorem adj_adj (h : Base T) (l : Word T.L) : adj T (adj T l) = l := by
  have (f : Test) : Deriv.cj (Deriv.cj f) = f := by ext x; exact conj_conj (f x)
  simp [adj, List.map_reverse, Function.comp_def, star_star h, this]

/-! ## The charge -/

/-- The charge on words. -/
def act (ch : Module.End ℂ T.L) (l : Word T.L) : Word T.L := l.map fun p => (ch p.1, p.2)

theorem act_cpt {ch : Module.End ℂ T.L} {l : Word T.L} (h : ∀ p ∈ l, HasCompactSupport p.2) :
    ∀ p ∈ act ch l, HasCompactSupport p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem act4 {ch : Module.End ℂ T.L} (h : ch ^ 4 = 1) (l : Word T.L) : act ch (act ch (act ch (act ch l))) = l := by
  have k (V) : ch (ch (ch (ch V))) = V := by
    have := LinearMap.congr_fun h V
    simpa [pow_succ] using this
  simp [act, Function.comp_def, k]

/-- For each local vector there is another one that gives the matrix elements with the charge moved to the right. -/
theorem lift (h : Base T) {ch : Module.End ℂ T.L} (hc : ChargeSymmetry T ch) {l : Word T.L}
    (hl : ∀ p ∈ l, HasCompactSupport p.2) : ∃ u : Word T.L, (∀ p ∈ u, HasCompactSupport p.2) ∧
    ∀ l' : Word T.L, (∀ p ∈ l', HasCompactSupport p.2) →
      ⟪(word (whole T) u : T.H), (word (whole T) l' : T.H)⟫_ℂ = ⟪(word (whole T) l : T.H), (word (whole T) (act ch l') : T.H)⟫_ℂ := by
  have c := act_cpt (ch := ch) (act_cpt (ch := ch) (act_cpt (ch := ch) (adj_cpt hl)))
  refine ⟨adj T (act ch (act ch (act ch (adj T l)))), adj_cpt c, fun l' hl' => ?_⟩
  have a := inner_word (whole T) h.toFields l' (adj T (act ch (act ch (act ch (adj T l)))))
  have b := inner_word (whole T) h.toFields (act ch l') l
  refine a.trans (Eq.trans ?_ b.symm)
  rw [adj_adj h]
  change vev T _ = vev T _
  rw [← hc.invariant _ (fun p hp => (List.mem_append.mp hp).elim (c p) (hl' p))]
  congr 1
  rw [List.map_append]
  exact congrArg (· ++ act ch l') (act4 hc.order _)

/-- **The coefficient of a neutral pair is neutral up to a power of the distance**, in each linear coordinate. -/
theorem ch_small (h : Base T) {ch : Module.End ℂ T.L} (hc : ChargeSymmetry T ch) (hφ : T.φ ∈ T.dim 6) (K : Kernel T 6 6)
    (pp : ∀ x y, x ≠ y → x 0 = 0 → y 0 = 0 → ∃ B, IsPair T T.φ T.φ x y B)
    {weight : ℕ} {δ : ℝ} {r : ℝ → ℝ}
    (hr : ∀ κ, ∀ V ∈ T.dim 6, ∀ W ∈ T.dim 6, ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ (r κ) → x 0 = 0 → y 0 = 0 →
      ∀ B b, IsPair T V W x y B → IsPoint T (K.D x y V W) b → ∀ v w : T.U.smooth,
        ‖B w v - K.c x y V W * ⟪(w : T.H), (v : T.H)⟫_ℂ - b w v‖ ≤
          C * dist x y ^ δ * ‖(T.U.energy weight w : T.H)‖ * ‖(T.U.energy weight v : T.H)‖)
    (κ : ℝ) (ℓ : T.L →ₗ[ℂ] ℂ) : ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ (r κ) → x 0 = 0 → y 0 = 0 →
      ‖ℓ (K.D x y T.φ T.φ - ch (K.D x y T.φ T.φ))‖ ≤ C * dist x y ^ δ := by
  classical
  obtain ⟨N, C, Φ, bd, pt, sep⟩ := forms h
  obtain ⟨C0, hC⟩ := hr κ _ hφ _ hφ
  let ι := {l : Word T.L // ∀ p ∈ l, HasCompactSupport p.2}
  -- one pair of local vectors
  have one (i : ι × ι) : ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ (r κ) → x 0 = 0 → y 0 = 0 →
      ‖Φ (K.D x y T.φ T.φ - ch (K.D x y T.φ T.φ)) (word (whole T) i.1.1) (word (whole T) i.2.1)‖ ≤ C * dist x y ^ δ := by
    obtain ⟨⟨l, hl⟩, l0, hl0⟩ := i
    obtain ⟨u, hu, eu⟩ := lift h hc hl
    -- `l0 = act ch l1`
    let l1 := act ch (act ch (act ch l0))
    have hl1 : ∀ p ∈ l1, HasCompactSupport p.2 := act_cpt (act_cpt (act_cpt hl0))
    have e1 : act ch l1 = l0 := act4 hc.order l0
    set w := word (whole T) l
    set v := word (whole T) l0
    set w' := word (whole T) u
    set v' := word (whole T) l1
    refine ⟨C0 * (‖(T.U.energy weight w : T.H)‖ * ‖(T.U.energy weight v : T.H)‖ +
      ‖(T.U.energy weight w' : T.H)‖ * ‖(T.U.energy weight v' : T.H)‖), fun x y p x0 y0 => ?_⟩
    obtain ⟨B, hB⟩ := pp x y p.1 x0 y0
    have a := hC x y p x0 y0 B _ hB (pt _) v w
    have b := hC x y p x0 y0 B _ hB (pt _) v' w'
    obtain ⟨f, hf⟩ := exists_shrinks x
    obtain ⟨g, hg⟩ := exists_shrinks y
    obtain ⟨e, he⟩ := exists_shrinks 0
    have q0 : ⟪(w' : T.H), (v' : T.H)⟫_ℂ = ⟪(w : T.H), (v : T.H)⟫_ℂ := by
      have := eu l1 hl1
      rwa [e1] at this
    have q1 : B w' v' = B w v := by
      refine tendsto_nhds_unique (hB f g hf hg v' w') ((hB f g hf hg v w).congr fun j => ?_)
      have := eu ((T.φ, f j) :: (T.φ, g j) :: l1) (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact shrinks_cpt hf j
        rcases List.mem_cons.mp hp with rfl | hp
        · exact shrinks_cpt hg j
        exact hl1 p hp)
      refine Eq.trans ?_ this.symm
      change _ = ⟪(w : T.H), (T.field (ch T.φ) (f j) (T.field (ch T.φ) (g j) (word (whole T) (act ch l1))) : T.H)⟫_ℂ
      rw [e1, hc.φ]
      simp [v]
    have q2 (X : T.L) : Φ X w' v' = Φ (ch X) w v := by
      refine tendsto_nhds_unique (pt X e he v' w') ((pt (ch X) e he v w).congr fun j => ?_)
      have := eu ((X, e j) :: l1) (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact shrinks_cpt he j
        exact hl1 p hp)
      refine Eq.trans ?_ this.symm
      change _ = ⟪(w : T.H), (T.field (ch X) (e j) (word (whole T) (act ch l1)) : T.H)⟫_ℂ
      rw [e1]
    rw [q0, q1, q2] at b
    set D := K.D x y T.φ T.φ
    have k : Φ (D - ch D) w v = (B w v - K.c x y T.φ T.φ * ⟪(w : T.H), (v : T.H)⟫_ℂ - Φ (ch D) w v) -
        (B w v - K.c x y T.φ T.φ * ⟪(w : T.H), (v : T.H)⟫_ℂ - Φ D w v) := by
      rw [map_sub]; simp only [Pi.sub_apply]; ring
    rw [k]
    refine (norm_sub_le _ _).trans ((add_le_add b a).trans (le_of_eq ?_))
    ring
  choose A hA using one
  -- the forms of local vectors span the dual of the finite-dimensional space
  haveI := h.dim_finite K.order
  let f (i : ι × ι) : Module.Dual ℂ (T.dim K.order) :=
    { toFun := fun X => Φ X (word (whole T) i.1.1) (word (whole T) i.2.1)
      map_add' := fun X Y => by simp
      map_smul' := fun c X => by simp }
  have hL : ℓ ∘ₗ (T.dim K.order).subtype ∈ Submodule.span ℂ (Set.range f) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range f)),
      Submodule.mem_dualAnnihilator]
    intro X hX
    have : (X : T.L) = 0 := sep X fun l l' hl hl' =>
      (Submodule.mem_dualCoannihilator _).mp hX (f (⟨l, hl⟩, ⟨l', hl'⟩)) (Submodule.subset_span ⟨_, rfl⟩)
    simp [this]
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hL
  refine ⟨∑ i ∈ a.support, ‖a i‖ * A i, fun x y p x0 y0 => ?_⟩
  have m : K.D x y T.φ T.φ - ch (K.D x y T.φ T.φ) ∈ T.dim K.order :=
    sub_mem (K.D_mem _ _ _ hφ _ hφ) (hc.dim _ _ (K.D_mem _ _ _ hφ _ hφ))
  have val := congrArg (fun g : Module.Dual ℂ (T.dim K.order) => g ⟨_, m⟩) ha
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply] at val
  rw [← val, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA i x y p x0 y0) (norm_nonneg _)

end LatticeDag.NeutralExp
