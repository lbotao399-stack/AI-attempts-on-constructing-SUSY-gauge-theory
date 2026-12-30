import Recon.Proof.AssembleAlg
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# `Assemble` from the decomposition `u a u'`

`Rep A T` says that `T = R(u) B(q) R(u')` for some decomposition `A = u (aa q) u'`. The operator is determined by `A`, the relation is closed under
products, and it is closed under limits because `SU(2)` is compact.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Complex Matrix GoT

namespace Recon
namespace Asm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The relations that `Assemble` assumes. -/
structure Rel (R : SL2 → H ≃ₗᵢ[ℂ] H) (B : Flow H) : Prop where
  mul : ∀ A C : SL2, Un A → Un C → ∀ v, R (A * C) v = R A (R C v)
  cont : ∀ v, ContinuousOn (fun A => R A v) {A | Un A}
  diag : ∀ A : SL2, Un A → (∀ t, A * aa t = aa t * A) → ∀ t v, R A (B.u t v) = B.u t (R A v)
  weyl : ∀ A : SL2, Un A → (∀ t, A * aa t = aa (-t) * A) → ∀ t v, R A (B.u t v) = B.u (-t) (R A v)
  one : ∀ r s φ : ℝ, 0 < r → 0 < s → 0 ≤ φ → φ < Real.pi → ∃ α q β : ℝ, 0 ≤ q ∧ aa r * rr φ * aa s = rr α * aa q * rr β ∧
      ∀ v, B.u r (R (rr φ) (B.u s v)) = R (rr α) (B.u q (R (rr β) v))

/-- `T = R(u) B(q) R(u')` for a decomposition `A = u (aa q) u'`. -/
def Rep (R : SL2 → H ≃ₗᵢ[ℂ] H) (B : Flow H) (A : SL2) (T : H → H) : Prop :=
  ∃ (u u' : SL2) (q : ℝ), Un u ∧ Un u' ∧ A = u * aa q * u' ∧ ∀ v, T v = R u (B.u q (R u' v))

variable {R : SL2 → H ≃ₗᵢ[ℂ] H} {B : Flow H}

theorem flow_zero (B : Flow H) (v : H) : B.u 0 v = v := (B.u 0).injective (by rw [← B.add, add_zero])

theorem Rel.id (h : Rel R B) (v : H) : R 1 v = v := (R 1).injective (by rw [← h.mul 1 1 un_one un_one, one_mul])

theorem Rel.inv (h : Rel R B) {A : SL2} (hA : Un A) (v : H) : R A (R A⁻¹ v) = v := by
  rw [← h.mul A _ hA (un_inv hA), mul_inv_cancel, h.id]

/-- The parameter can be taken nonnegative. -/
theorem Rep.pos (h : Rel R B) {A : SL2} {T : H → H} (p : Rep R B A T) :
    ∃ (u u' : SL2) (q : ℝ), Un u ∧ Un u' ∧ 0 ≤ q ∧ A = u * aa q * u' ∧ ∀ v, T v = R u (B.u q (R u' v)) := by
  obtain ⟨u, u', q, hu, hu', e, t⟩ := p
  rcases le_total 0 q with hq | hq
  · exact ⟨u, u', q, hu, hu', hq, e, t⟩
  have hw := rr_un Real.pi
  refine ⟨u * rr Real.pi, (rr Real.pi)⁻¹ * u', -q, un_mul hu hw, un_mul (un_inv hw) hu', by linarith, ?_, fun v => ?_⟩
  · calc A = u * (aa (- -q) * rr Real.pi) * (rr Real.pi)⁻¹ * u' := by rw [e, neg_neg]; group
      _ = _ := by rw [← weyl]; group
  · rw [t, h.mul _ _ hu hw, h.weyl _ hw weyl, neg_neg, h.mul _ _ (un_inv hw) hu', h.inv hw]

/-- The operator is determined by the matrix. -/
theorem Rep.unique (h : Rel R B) {A : SL2} {T T' : H → H} (p : Rep R B A T) (p' : Rep R B A T') : T = T' := by
  obtain ⟨u, u', q, hu, hu', hq, e, t⟩ := p.pos h
  obtain ⟨v, v', r, hv, hv', hr, f, t'⟩ := p'.pos h
  obtain rfl := param_unique hu hu' hv hv' hq hr e f
  funext x
  rw [t, t']
  rcases hq.eq_or_lt with rfl | hq
  · rw [flow_zero, flow_zero, ← h.mul _ _ hu hu', ← h.mul _ _ hv hv']
    rw [aa_zero, mul_one] at e f
    rw [← e, ← f]
  · have hm := un_mul (un_inv hv) hu
    have k : v⁻¹ * u * aa q = aa q * (v' * u'⁻¹) := by
      calc v⁻¹ * u * aa q = v⁻¹ * (u * aa q * u') * u'⁻¹ := by group
        _ = v⁻¹ * (v * aa q * v') * u'⁻¹ := by rw [← e, f]
        _ = _ := by group
    obtain ⟨m, c⟩ := rigid hm (un_mul hv' (un_inv hu')) hq k
    have a : u = v * (v⁻¹ * u) := by group
    have b : v' = v⁻¹ * u * u' := by rw [m]; group
    rw [b, h.mul _ _ hm hu', ← h.diag _ hm c, ← h.mul _ _ hv hm, ← a]

theorem Rep.left (h : Rel R B) {A w : SL2} {T : H → H} (hw : Un w) (p : Rep R B A T) : Rep R B (w * A) fun v => R w (T v) := by
  obtain ⟨u, u', q, hu, hu', e, t⟩ := p
  exact ⟨w * u, u', q, un_mul hw hu, hu', by rw [e]; group, fun v => by simp only [t, h.mul _ _ hw hu]⟩

theorem Rep.right (h : Rel R B) {A w : SL2} {T : H → H} (hw : Un w) (p : Rep R B A T) : Rep R B (A * w) fun v => T (R w v) := by
  obtain ⟨u, u', q, hu, hu', e, t⟩ := p
  exact ⟨u, u' * w, q, hu, un_mul hu' hw, by rw [e]; group, fun v => by simp only [t, h.mul _ _ hu' hw]⟩

theorem Rep.unit (h : Rel R B) {A : SL2} (hA : Un A) : Rep R B A (R A) :=
  ⟨A, 1, 0, hA, un_one, by rw [aa_zero]; group, fun v => by rw [flow_zero, h.id]⟩

theorem Rep.boost (h : Rel R B) (t : ℝ) : Rep R B (aa t) (B.u t) :=
  ⟨1, 1, t, un_one, un_one, by group, fun v => by rw [h.id, h.id]⟩

/-- The core of the product rule. -/
theorem Rep.core (h : Rel R B) {r s φ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi) :
    Rep R B (aa r * rr φ * aa s) fun v => B.u r (R (rr φ) (B.u s v)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [flow_zero, aa_zero, one_mul]
    exact (Rep.boost h s).left h (rr_un φ)
  rcases hs.eq_or_lt with rfl | hs
  · simp only [flow_zero, aa_zero, mul_one]
    exact (Rep.boost h r).right h (rr_un φ)
  rcases h1.eq_or_lt with rfl | h1
  · have a : aa r * rr Real.pi * aa s = aa (r + -s) * rr Real.pi := by rw [mul_assoc, weyl, aa_add, mul_assoc]
    have b : (fun v => B.u r (R (rr Real.pi) (B.u s v))) = fun v => B.u (r + -s) (R (rr Real.pi) v) := by
      funext v; rw [h.weyl _ (rr_un _) weyl, B.add]
    rw [a, b]
    exact (Rep.boost h _).right h (rr_un _)
  · obtain ⟨α, q, β, -, e, t⟩ := h.one r s φ hr hs h0 h1
    exact ⟨rr α, rr β, q, rr_un α, rr_un β, e, t⟩

theorem Rep.mul (h : Rel R B) {A C : SL2} {T S : H → H} (p : Rep R B A T) (p' : Rep R B C S) : Rep R B (A * C) fun v => T (S v) := by
  obtain ⟨u, u', r, hu, hu', hr, e, t⟩ := p.pos h
  obtain ⟨v, v', s, hv, hv', hs, f, t'⟩ := p'.pos h
  obtain ⟨x, φ, y, h0, h1, k⟩ := euler (un_mul hu' hv)
  have c := (((Rep.core h hr hs h0 h1).left h (dd_un x)).left h hu).right h (dd_un y) |>.right h hv'
  have a : A * C = u * (dd x * (aa r * rr φ * aa s)) * dd y * v' := by
    calc A * C = u * aa r * (u' * v) * aa s * v' := by rw [e, f]; group
      _ = u * (aa r * dd x) * rr φ * (dd y * aa s) * v' := by rw [k]; group
      _ = _ := by rw [← dd_comm x r, dd_comm y s]; group
  rw [a]
  convert c using 2 with w
  rw [t, t', ← h.mul _ _ hu' hv, k, h.mul _ _ (un_mul (dd_un x) (rr_un φ)) (dd_un y), h.mul _ _ (dd_un x) (rr_un φ),
    h.diag _ (dd_un x) (dd_comm x), ← h.diag _ (dd_un y) (dd_comm y)]

/-! ## Limits -/

theorem un_closed : IsClosed {A : SL2 | Un A} := by
  have : {A : SL2 | Un A} = {A : SL2 | A.1 * A.1ᴴ = 1} := by ext A; exact mem_unitaryGroup_iff
  rw [this]
  exact isClosed_eq (continuous_subtype_val.matrix_mul continuous_subtype_val.matrix_conjTranspose) continuous_const

theorem un_compact : IsCompact {A : SL2 | Un A} := by
  have c : IsClosed (Set.range (Subtype.val : SL2 → Matrix (Fin 2) (Fin 2) ℂ)) := by
    have : Set.range (Subtype.val : SL2 → Matrix (Fin 2) (Fin 2) ℂ) = {M | M.det = 1} := Subtype.range_val
    rw [this]
    exact isClosed_eq (continuous_id.matrix_det) continuous_const
  have k : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have e : Topology.IsClosedEmbedding (Subtype.val : SL2 → Matrix (Fin 2) (Fin 2) ℂ) := ⟨⟨⟨rfl⟩, Subtype.val_injective⟩, c⟩
  refine (e.isCompact_preimage k).of_isClosed_subset un_closed fun A hA => ?_
  exact fun i _ j _ => by simpa using entry_norm_bound_of_unitary hA i j

/-- Isometries that converge on each vector converge on a convergent family. -/
theorem lim_apply {X : Type} {l : Filter X} {U : X → H ≃ₗᵢ[ℂ] H} {V : H ≃ₗᵢ[ℂ] H} (hU : ∀ v, Tendsto (fun x => U x v) l (𝓝 (V v)))
    {w : X → H} {w₀ : H} (hw : Tendsto w l (𝓝 w₀)) : Tendsto (fun x => U x (w x)) l (𝓝 (V w₀)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have a := tendsto_iff_dist_tendsto_zero.mp hw
  have b := tendsto_iff_dist_tendsto_zero.mp (hU w₀)
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) (by simpa using a.add b)
  refine (dist_triangle _ (U x w₀) _).trans (add_le_add (le_of_eq ?_) le_rfl)
  exact (U x).dist_map _ _

/-- A family of operators with decompositions is continuous. -/
theorem Rep.continuous (h : Rel R B) {L : SL2 → H → H} (p : ∀ A, Rep R B A (L A)) (v : H) : Continuous fun A => L A v := by
  choose u u' q hu hu' hq e t using fun A => (p A).pos h
  refine continuous_iff_ultrafilter.mpr fun A 𝒰 hA => ?_
  obtain ⟨x, hx, lx⟩ := un_compact.ultrafilter_le_nhds (𝒰.map u) (le_principal_iff.mpr (mem_map.mpr (univ_mem' hu)))
  obtain ⟨y, hy, ly⟩ := un_compact.ultrafilter_le_nhds (𝒰.map u') (le_principal_iff.mpr (mem_map.mpr (univ_mem' hu')))
  have hT : Continuous fun A : SL2 => ‖(A.1ᴴ * A.1).trace‖ :=
    ((continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_subtype_val).matrix_trace).norm
  have bd : ∀ᶠ C in (𝒰 : Filter SL2), q C ∈ Set.Icc 0 (‖(A.1ᴴ * A.1).trace‖ + 1) := by
    filter_upwards [hA ((hT.tendsto A).eventually_lt_const (lt_add_one _))] with C hC
    refine ⟨hq C, le_trans ?_ hC.le⟩
    rw [trace_kak (hu C) (hu' C) (e C), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by have := Real.cosh_pos (q C); positivity)]
    have a := Real.add_one_le_exp (q C)
    have b := Real.exp_pos (-q C)
    rw [Real.cosh_eq]; linarith
  obtain ⟨z, -, lz⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map q) (le_principal_iff.mpr bd)
  have lx : Tendsto u 𝒰 (𝓝 x) := lx
  have ly : Tendsto u' 𝒰 (𝓝 y) := ly
  have lz : Tendsto q 𝒰 (𝓝 z) := lz
  have hv {f : SL2 → SL2} {a b c : SL2 → SL2} {a₀ b₀ c₀ : SL2} (ha : Tendsto a 𝒰 (𝓝 a₀)) (hb : Tendsto b 𝒰 (𝓝 b₀)) (hc : Tendsto c 𝒰 (𝓝 c₀))
      (hf : ∀ C, f C = a C * b C * c C) : Tendsto f 𝒰 (𝓝 (a₀ * b₀ * c₀)) := by
    refine tendsto_subtype_rng.mpr ?_
    have k : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ => M.1 * M.2.1 * M.2.2 :=
      (continuous_fst.matrix_mul (continuous_fst.comp continuous_snd)).matrix_mul (continuous_snd.comp continuous_snd)
    have := (k.tendsto (a₀.1, b₀.1, c₀.1)).comp ((tendsto_subtype_rng.mp ha).prodMk_nhds
      ((tendsto_subtype_rng.mp hb).prodMk_nhds (tendsto_subtype_rng.mp hc)))
    exact this.congr fun C => by simp [hf, SpecialLinearGroup.coe_mul]
  have E : A = x * aa z * y := by
    haveI : T2Space SL2 := inferInstanceAs (T2Space {M : Matrix (Fin 2) (Fin 2) ℂ // M.det = 1})
    exact tendsto_nhds_unique hA (hv (f := id) lx ((aa_cont.tendsto z).comp lz) ly e)
  have within {f : SL2 → SL2} {a : SL2} (hf : ∀ C, Un (f C)) (ha : Un a) (l : Tendsto f 𝒰 (𝓝 a)) (w : H) :
      Tendsto (fun C => R (f C) w) 𝒰 (𝓝 (R a w)) :=
    (h.cont w a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨l, Eventually.of_forall hf⟩)
  have lim := lim_apply (within hu hx lx) (lim_apply (U := fun C => B.u (q C)) (V := B.u z)
    (fun w => ((B.cont w).tendsto z).comp lz) (within hu' hy ly v))
  have fin : L A v = R x (B.u z (R y v)) := congrFun ((p A).unique h ⟨x, y, z, hx, hy, E, fun _ => rfl⟩) v
  show Tendsto (fun C => L C v) 𝒰 (𝓝 (L A v))
  rw [fin]
  exact lim.congr fun C => (t C v).symm

end Asm

open Asm in
/-- The representation, if each matrix has a decomposition. -/
theorem assemble_of (hK : KAK) : Assemble := by
  intro H _ _ _ R B h1 h2 h3 h4 h5
  have h : Rel R B := ⟨h1, h2, h3, h4, h5⟩
  choose u u' q hu hu' _ e using hK
  let L (A : SL2) : H ≃ₗᵢ[ℂ] H := R (u A) * (B.u (q A) * R (u' A))
  have p (A : SL2) : Rep R B A (L A) := ⟨u A, u' A, q A, hu A, hu' A, e A, fun _ => rfl⟩
  refine ⟨MonoidHom.mk' L fun A C => LinearIsometryEquiv.ext fun v => congrFun ((p (A * C)).unique h ((p A).mul h (p C))) v,
    Rep.continuous h p, fun A hA => LinearIsometryEquiv.ext fun v => congrFun ((p A).unique h (Rep.unit h hA)) v,
    fun t => LinearIsometryEquiv.ext fun v => congrFun ((p (aa t)).unique h (Rep.boost h t)) v⟩

end Recon
