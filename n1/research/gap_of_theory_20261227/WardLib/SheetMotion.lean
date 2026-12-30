import WardLib.SheetDelta
import WardLib.SheetFrame
import WardLib.SheetLimit
import WardLib.SheetTests
import WardLib.LabRot
import XuGap.AngularColumn
import XuGap.MatchedCut
noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

/-! The words of `AngularSheet` on the tensors of a table: the mean coefficient, the column, the motion and its
stabilizer (T10). -/
namespace GoT.WardLib.SheetMotion
open Tens GoT Ward Theory SheetSpace SheetRay LabRot GoT.WardProof GoT.WardProof.SphereMean

variable {T : Theory}

theorem small_s {r : ℝ} (hr : 0 < r) : ∀ᶠ t : ℝ in atTop, Real.exp (-t) ≤ r :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hr)).mono fun _ h => h.le

section table
variable {n m : ℕ} {S : T.ShortDistance n m} {D : ℕ} (τ : Table S T.φb D)

/-- the value of the word of `V` with `φb` on a tensor -/
def word (s : ℝ) (V : T.L) : E D →ₗ[ℂ] T.L := τ.G s V + τ.G' s V
theorem word_mem (s V x) : word τ s V x ∈ T.dim S.order := add_mem (τ.mem s V x).1 (τ.mem s V x).2

theorem word_e1 {s : ℝ} (s0 : 0 < s) (s1 : s ≤ S.r₀ (1 / 2)) {V : T.L} (hV : V ∈ T.dim 7) {w : E4} (hw : ‖w‖ = 1) :
    word τ s V (e1 D w) = S.dAt V T.φb s w + S.dAt T.φb V s w := by
  have k := τ.eq s s0 s1 V hV w 0 hw
  rw [word, LinearMap.add_apply, e1, k.1, k.2]

theorem word_mean (h : Core T) (hn : 7 ≤ n) (hm : 7 ≤ m) {c M} (hM : S.IsMean c M) {s : ℝ} (s0 : 0 < s)
    (s1 : s ≤ S.r₀ (1 / 2)) {V : T.L} (hV : V ∈ T.dim 7) :
    word τ s V (SheetSpace.m D) = M s V T.φb + M s T.φb V := by
  have f1 : T.φb ∈ T.dim n := h.dim_mono (by omega) h.φ_dim.2
  have f2 : T.φb ∈ T.dim m := h.dim_mono (by omega) h.φ_dim.2
  have v1 := h.dim_mono hn hV
  have v2 := h.dim_mono hm hV
  have a : τ.G s V (SheetSpace.m D) = M s V T.φb := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ℓ
    rw [map_sub, sub_eq_zero, hM.mean s s0 s1 V v1 _ f2 ℓ, ave]
    refine (lin_m (ℓ ∘ₗ τ.G s V)).trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
    exact congrArg ℓ (τ.eq s s0 s1 V hV w 0 (norm_S3 w)).1
  have b : τ.G' s V (SheetSpace.m D) = M s T.φb V := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ℓ
    rw [map_sub, sub_eq_zero, hM.mean s s0 s1 _ f1 V v2 ℓ, ave]
    refine (lin_m (ℓ ∘ₗ τ.G' s V)).trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
    exact congrArg ℓ (τ.eq s s0 s1 V hV w 0 (norm_S3 w)).2
  rw [word, LinearMap.add_apply, a, b]

/-! ### the column -/
def azL (T : Theory) (ν : Fin 4) : XuGap.WeylPair →ₗ[ℂ] T.L :=
  (3 / (2 * T.r * T.a) : ℂ) • ((LinearMap.proj 0).smulRight (T.δ 1 (T.R ν)) - (LinearMap.proj 1).smulRight (T.δ 0 (T.R ν)))
theorem azL_apply (ν z) : azL T ν z = az T z ν := rfl
theorem az_dim (h : Core T) (z ν) : az T z ν ∈ T.dim 7 :=
  Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (h.δ_dim 1 6 _ (h.R_dim ν)).1)
    (Submodule.smul_mem _ _ (h.δ_dim 0 6 _ (h.R_dim ν)).1))

/-- the displacement in the polarization `z`, linear in the tensor and in `z` -/
def disp (s : ℝ) : E D →ₗ[ℂ] XuGap.WeylPair →ₗ[ℂ] T.L :=
  LinearMap.flip (∑ ν, (((s / 2 : ℝ) : ℂ) • (τ.H ν s - τ.H' ν s)) ∘ₗ azL T ν)
theorem disp_apply (s x z) : disp τ s x z = ∑ ν, ((s / 2 : ℝ) : ℂ) • (τ.H ν s (az T z ν) x - τ.H' ν s (az T z ν) x) := by
  simp only [disp, LinearMap.flip_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, azL_apply]
theorem disp_mem (s x z) : disp τ s x z ∈ T.dim S.order := by
  rw [disp_apply]
  exact Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _ (sub_mem (τ.memH ν s _ x).1 (τ.memH ν s _ x).2)

variable {M : Model T} (Fr : Frame M) {u : XuGap.WeylPair} (hu : XuGap.spinRay u 0 = 1) (R : E4 ≃ₗᵢ[ℝ] E4)
  (hR : ∀ w, euc (R w) = (gg Fr hu).1.1 * euc w * (gg Fr hu).2.1ᵀ)

include hR in
theorem disp_turn (h : Core T) (RC : Stmt.RotationCovariance) (hn : 7 ≤ n) (hm : 7 ≤ m) {s : ℝ} (s0 : 0 < s)
    (s1 : s ≤ S.r₀ (1 / 2)) {w η : E4} (hw : ‖w‖ = 1) :
    T.rot (gg Fr hu) (disp τ s (e2 D w η) (conj u)) = Theory.vD S s (R w) (R η) := by
  have f1 : T.φb ∈ T.dim n := h.dim_mono (by omega) h.φ_dim.2
  have f2 : T.φb ∈ T.dim m := h.dim_mono (by omega) h.φ_dim.2
  obtain ⟨u1, u2⟩ := gg_unitary Fr hu
  let g := gg Fr hu
  let X := ∑ ν, (η ν : ℂ) • az T (conj u) ν
  have hX : X ∈ T.dim 7 := Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _ (az_dim h _ ν)
  have fs (g) : T.rot g T.φb = T.φb := (h.φ_scalar g).2
  have e : T.rot g X = ∑ ν, ((R η) ν : ℂ) • T.abar ν := az_turn Fr hu h RC η (R η) (hR η)
  have c1 := (ArcMotion.cov (S := S) h (g := g) u1 u2 (hR w) (h.rot_dim g _ _ (h.dim_mono hn hX)) f2 s).2
  have c2 := (ArcMotion.cov (S := S) h (g := g) u1 u2 (hR w) f1 (h.rot_dim g _ _ (h.dim_mono hm hX)) s).2
  rw [Radial.inv_rot, fs, e] at c1 c2
  have d : disp τ s (e2 D w η) (conj u) = ((s / 2 : ℝ) : ℂ) • (S.dAt X T.φb s w - S.dAt T.φb X s w) := by
    rw [disp_apply, ← Finset.smul_sum]
    congr 1
    have k (ν) := τ.eqH s s0 s1 _ (az_dim h (conj u) ν) w (cx η) hw ν
    simp only [e2, fun ν => (k ν).1, fun ν => (k ν).2, Finset.sum_sub_distrib]
    simp only [X, ShortDistance.dAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  rw [d, map_smul, map_sub, ← c1, ← c2, Theory.vD]
  simp only [ShortDistance.dAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ofReal_mul, MulAction.mul_smul,
    ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]

theorem fin_inl (h : Core T) (N : ℕ) : FiniteDimensional ℂ ((T.dim N).map (inl T)) := by
  have := h.dim_finite N
  infer_instance

theorem col (h : Core T) : ∃ K : XuGap.AngularColumn (probes (Lab T)) (EuclideanSpace ℂ (Fin (d₂ D))),
    ∀ x z t, K.N.localSum (x, z) t = (I * k' T) • inl T (disp τ (Real.exp (-t)) (jj D x) z) := by
  have := fin_inl h S.order
  obtain ⟨K, hK⟩ := SheetTests.column (fun t : ℝ =>
    LinearMap.compr₂ (disp τ (Real.exp (-t)) ∘ₗ jj D) ((I * k' T) • inl T)) ((T.dim S.order).map (inl T))
    fun t e z => by
      change (I * k' T) • inl T (disp τ (Real.exp (-t)) (jj D e) z) ∈ _
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (disp_mem τ _ _ _))
  exact ⟨K, fun x z t => hK x z t⟩

theorem wordU (h : Core T) (V : T.L) : ∃ U : XuGap.AngularWord (probes (Lab T)) (EuclideanSpace ℂ (Fin (d₁ D))),
    ∀ x t, U.localSum (iA D x) t = inl T (word τ (Real.exp (-t)) V x) := by
  have := fin_inl h S.order
  obtain ⟨U, hU⟩ := SheetTests.family (fun t : ℝ =>
    inl T ∘ₗ word τ (Real.exp (-t)) V ∘ₗ (iA D).symm.toLinearEquiv.toLinearMap) ((T.dim S.order).map (inl T))
    fun t e => Submodule.mem_map_of_mem (word_mem τ _ _ _)
  refine ⟨U, fun x t => (hU _ t).trans ?_⟩
  change inl T (word τ _ V ((iA D).symm (iA D x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-! ### the motion -/
theorem qq_ne (h : Core T) : ModelCharges.qq T ≠ 0 := fun e => by
  have := k_mul h
  rw [e, zero_mul] at this
  exact neg_ne_zero.mpr I_ne_zero this.symm

variable {N : ℕ} (Φ : Fin N → E D →ₗ[ℂ] T.L)

/-- the fields of the primitive on a tensor -/
def prim (k : Fin N) (x : E D) : Lab T :=
  (k' T / ModelCharges.qq T) • inl T (T.rot (gg Fr hu)⁻¹ (Φ k (act D (Om R) x)))

include hR in
/-- the descent relation on all of `B` -/
theorem relation (AD : Ward.AngularDescent) (SD : Ward.StarDescent) (h : Core T) (RC : Stmt.RotationCovariance)
    (Di : Ward.Dictionary) (hn : 10 ≤ n) (hm : 10 ≤ m) {b} (hb : T.IsPrimitive b) (a : Fin N → ℝ → ℂ)
    (hF : ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ w η : E4, ‖w‖ = 1 →
      T.bi (fun μ => Theory.zD S b μ s w η) 1 1 = ∑ k, a k s • Φ k (e2 D w η))
    {x : E D} (hx : x ∈ B D) (f : Lab T →ₗ[ℂ] ℂ) :
    Tendsto (fun t : ℝ => f (inl T (word τ (Real.exp (-t)) (ρ Fr hu) (dL D x)) -
      M.F.nullD u ((I * k' T) • inl T (disp τ (Real.exp (-t)) x (conj u))) -
      M.F.rightHook.q (XuGap.oppositeColumn u) (∑ k, a k (Real.exp (-t)) • prim Fr hu R Φ k x))) atTop (𝓝 0) := by
  induction hx using Submodule.span_induction with
  | zero => simp [prim]
  | add x y _ _ hx hy =>
    have := hx.add hy
    rw [add_zero] at this
    refine this.congr fun t => ?_
    simp only [prim, map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib, map_sub]
    ring
  | smul c x _ hx =>
    have := hx.const_mul c
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    simp only [prim, map_smul, LinearMap.smul_apply, map_sub, smul_eq_mul, Finset.mul_sum, map_sum, mul_sub]
    congr 1
    · congr 1; ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  | mem x hx =>
    obtain ⟨w, η, hw, hη, o, rfl⟩ := hx
    refine (SheetLimit.limit AD SD h Fr hu hn hm S b hb τ R hR w η hw hη o f).congr' ?_
    filter_upwards [small_s (S.r₀_pos (1 / 2))] with t ht
    have s0 := Real.exp_pos (-t)
    set s := Real.exp (-t)
    have q0 := qq_ne h
    have p1 : M.F.nullD u ((I * k' T) • inl T (disp τ s (e2 D w η) (conj u))) =
        inl T (T.rot (gg Fr hu)⁻¹ (k' T • T.dd 1 1 (Theory.vD S s (R w) (R η)))) := by
      rw [map_smul, inl_apply, null Fr hu h RC Di, disp_turn τ Fr hu R hR h RC (by omega) (by omega) s0 ht hw,
        ← inl_apply, ← LinearMap.map_smul (inl T), ← LinearMap.map_smul (T.rot (gg Fr hu)⁻¹), smul_smul]
      congr 3
      linear_combination (-k' T) * I_sq
    have q1 : M.F.rightHook.q (XuGap.oppositeColumn u) (∑ k, a k s • prim Fr hu R Φ k (e2 D w η)) =
        inl T (T.rot (gg Fr hu)⁻¹ (k' T • T.δ 0 (T.bi (fun μ => Theory.zD S b μ s (R w) (R η)) 1 1))) := by
      have : ∑ k, a k s • prim Fr hu R Φ k (e2 D w η) = inl T (T.rot (gg Fr hu)⁻¹
          ((k' T / ModelCharges.qq T) • T.bi (fun μ => Theory.zD S b μ s (R w) (R η)) 1 1)) := by
        rw [hF s s0 ht _ _ (by rw [R.norm_map, hw])]
        simp only [prim, act_e2, Finset.smul_sum, map_sum, map_smul]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
      rw [this, inl_apply, q Fr hu h RC Di, Radial.rot_inv, LinearMap.map_smul (T.δ 0), smul_smul, mul_div_cancel₀ _ q0]
      rfl
    rw [p1, q1, ← map_sub, ← map_sub, word, LinearMap.add_apply, inl_apply]
    congr 2
    rw [smul_add, map_add, sub_sub]
end table

end GoT.WardLib.SheetMotion
