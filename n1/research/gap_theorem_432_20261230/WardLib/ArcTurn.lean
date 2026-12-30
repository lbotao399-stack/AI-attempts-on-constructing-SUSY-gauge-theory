import GoT.Stmt.VacuumValue
import WardLib.ArcMotion

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

/-! The derivative along every great circle of directions, from the equation of motion at labels. Used by N7. -/

namespace GoT.WardProof.ArcMotion

open Theory Spread Pairs ArcSpan

variable {T : Theory} {N M : ℕ} {S : T.ShortDistance N M}

theorem euc_lin (a b : ℝ) (x y : E4) : euc (a • x + b • y) = (a : ℂ) • euc x + (b : ℂ) • euc y := by
  simp only [euc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

theorem cov (h : Core T) {v v' : E4} {g : SL2 × SL2} (h1 : g.1.1 ∈ unitary M2) (h2 : g.2.1 ∈ unitary M2)
    (hg : euc v = g.1.1 * euc v' * g.2.1ᵀ) {V W : T.L} (hV : V ∈ T.dim N) (hW : W ∈ T.dim M) (s : ℝ) :
    S.cAt V W s v = S.cAt (T.rot g⁻¹ V) (T.rot g⁻¹ W) s v' ∧
      S.dAt V W s v = T.rot g (S.dAt (T.rot g⁻¹ V) (T.rot g⁻¹ W) s v') := by
  have e (c : ℝ) : euc (c • v) = g.1.1 * euc (c • v') * g.2.1ᵀ := by
    rw [Pole.euc_smul, Pole.euc_smul, hg, Matrix.mul_smul, Matrix.smul_mul]
  have k := S.covariant g.1 g.2 h1 h2 ((s / 2) • v') (-((s / 2) • v')) ((s / 2) • v) (-((s / 2) • v)) (e _)
    (by rw [← neg_smul, ← neg_smul]; exact e _) _ (h.rot_dim g⁻¹ N V hV) _ (h.rot_dim g⁻¹ M W hW)
  rwa [show ((g.1, g.2) : SL2 × SL2) = g from rfl, Radial.rot_inv, Radial.rot_inv] at k

theorem inv_turn {v v' : E4} {g : SL2 × SL2} (hg : euc v = g.1.1 * euc v' * g.2.1ᵀ) :
    euc v' = (g⁻¹).1.1 * euc v * (g⁻¹).2.1ᵀ := by
  have a : (g⁻¹).1.1 * g.1.1 = 1 := congrArg Subtype.val (inv_mul_cancel g.1)
  have b : (g⁻¹).2.1 * g.2.1 = 1 := congrArg Subtype.val (inv_mul_cancel g.2)
  calc euc v' = ((g⁻¹).1.1 * g.1.1) * euc v' * ((g⁻¹).2.1 * g.2.1)ᵀ := by rw [a, b]; simp
    _ = _ := by rw [hg, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

theorem main (AF : Ward.AngularFinite) (SF : Stmt.StaticField) (VV : Stmt.VacuumValue)
    (RC : Stmt.RotationCovariance) (h : Core T) {n m : ℕ} (hn : n + 2 ≤ N) (hm : m + 2 ≤ M)
    (H1 : ∀ vev : T.L →ₗ[ℂ] ℂ, (∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x) →
      ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, Moves S 1 vev V W)
    (H0 : ∀ ℓ : T.L →ₗ[ℂ] ℂ, (∀ V, T.Static V → ℓ V = 0) → ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, Moves S 0 ℓ V W)
    {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (P : T.Probe) :
    ∃ C δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ s, 0 < s → s ≤ r → ∀ w η : E4, ‖w‖ = 1 → ‖η‖ = 1 → ⟪w, η⟫_ℝ = 0 →
    ∃ d : ℂ, HasDerivAt (fun t => P.on (S.cAt V W s (arc w η t)) (S.dAt V W s (arc w η t))) d 0 ∧
      ‖d - ∑ μ, ((s / 2 * η μ : ℝ) : ℂ) *
        (P.on (S.cAt (T.der μ V) W s w) (S.dAt (T.der μ V) W s w) -
          P.on (S.cAt V (T.der μ W) s w) (S.dAt V (T.der μ W) s w))‖ ≤ C * s ^ δ := by
  obtain ⟨vev, hv, -, -, hr, -⟩ := VV T h
  obtain ⟨X, fX, dX, hX⟩ := fin2 (S := S) AF h
  obtain ⟨c, hc⟩ := deriv_comb dX
  have up {V} (hV : V ∈ T.dim n) : V ∈ T.dim N := h.dim_mono (by omega) hV
  have up' {W} (hW : W ∈ T.dim m) : W ∈ T.dim M := h.dim_mono (by omega) hW
  let p (s t : ℝ) : E4 := (s / 2) • arc e₁' e₂ t
  let z (s : ℝ) : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ := ∑ t ∈ c.support, c t • S.c (p s t) (-p s t) -
    ((s / 2 : ℝ) : ℂ) • (S.c (p s 0) (-p s 0) ∘ₗ T.der 2 - (S.c (p s 0) (-p s 0)).compl₂ (T.der 2))
  let Z (s : ℝ) : T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L := ∑ t ∈ c.support, c t • S.D (p s t) (-p s t) -
    ((s / 2 : ℝ) : ℂ) • (S.D (p s 0) (-p s 0) ∘ₗ T.der 2 - (S.D (p s 0) (-p s 0)).compl₂ (T.der 2))
  have zZ (s : ℝ) (lam : ℂ) (ℓ : T.L →ₗ[ℂ] ℂ) (V W : T.L) : lam * z s V W + ℓ (Z s V W) =
      (c.sum fun t a => a * g S lam ℓ V W s t) - F S lam ℓ V W s 0 := by
    rw [F_zero]
    simp only [z, Z, g, ShortDistance.cAt, ShortDistance.dAt, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, map_sub, map_sum, map_smul, smul_eq_mul,
      Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, p]
    have this (t) : lam * (c t * S.c ((s / 2) • arc e₁' e₂ t) (-((s / 2) • arc e₁' e₂ t)) V W) =
      c t * (lam * S.c ((s / 2) • arc e₁' e₂ t) (-((s / 2) • arc e₁' e₂ t)) V W) := by ring
    simp only [this]
    ring
  have small {lam : ℂ} {ℓ : T.L →ₗ[ℂ] ℂ} {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m)
      (H : Moves S lam ℓ V W) : Pow fun s => lam * z s V W + ℓ (Z s V W) := by
    obtain ⟨C, δ, r, d0, r0, k⟩ := start AF h hn hm hV hW H
    refine ⟨C, δ, min r (S.r₀ (1 / 2)), d0, lt_min r0 (S.r₀_pos _), fun s s0 sr => ?_⟩
    beta_reduce
    rw [zZ, ← hc _ (hX V (up hV) W (up' hW) s s0 (sr.trans (min_le_right _ _)) lam ℓ)]
    exact k s s0 (sr.trans (min_le_left _ _))
  have ZK (s : ℝ) : ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, Z s V W ∈ T.dim S.order := by
    intro V hV W hW
    simp only [Z, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.compl₂_apply]
    exact sub_mem (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (S.D_mem _ _ V (up hV) W (up' hW)))
      (Submodule.smul_mem _ _ (sub_mem
        (S.D_mem _ _ _ (h.dim_mono hn (h.der_dim 2 n V hV)) W (up' hW))
        (S.D_mem _ _ V (up hV) _ (h.dim_mono hm (h.der_dim 2 m W hW)))))
  obtain ⟨C, δ, r, d0, r0, k⟩ := spread SF RC h hv hr (ι := Unit) (fun _ => z) (fun _ => Z) (fun _ => ZK)
    (fun _ V hV W hW => ⟨by simpa using small hV hW (H1 vev hv V hV W hW), fun ℓ l0 => by
      simpa using small hV hW (H0 ℓ l0 V hV W hW)⟩) hV hW 1 P
  refine ⟨C, δ, min r (S.r₀ (1 / 2)), d0, lt_min r0 (S.r₀_pos _), fun s s0 sr w η nw nη o => ?_⟩
  obtain ⟨γ, u1, u2, gw, gη⟩ := trans2 nw nη o
  have k := k s s0 (sr.trans (min_le_left _ _)) γ u1 u2 (fun _ => 1) (fun _ => by simp)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, one_smul] at k
  have mV := h.rot_dim γ⁻¹ n V hV
  have mW := h.rot_dim γ⁻¹ m W hW
  let L := P.ev ∘ₗ T.rot γ
  have on {v v' : E4} (hg : euc v = γ.1.1 * euc v' * γ.2.1ᵀ) {V W : T.L} (hV : V ∈ T.dim N) (hW : W ∈ T.dim M) :
      P.on (S.cAt V W s v) (S.dAt V W s v) =
        P.lam * S.cAt (T.rot γ⁻¹ V) (T.rot γ⁻¹ W) s v' + L (S.dAt (T.rot γ⁻¹ V) (T.rot γ⁻¹ W) s v') := by
    obtain ⟨a, b⟩ := cov (S := S) h u1 u2 hg hV hW s
    rw [a, b]; rfl
  have ga (t : ℝ) : euc (arc w η t) = γ.1.1 * euc (arc e₁' e₂ t) * γ.2.1ᵀ := by
    rw [arc, arc, euc_lin, euc_lin, gw, gη]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have fe : (fun t => P.on (S.cAt V W s (arc w η t)) (S.dAt V W s (arc w η t))) =
      g S P.lam L (T.rot γ⁻¹ V) (T.rot γ⁻¹ W) s := funext fun t => on (ga t) (up hV) (up' hW)
  have me := hX _ (up mV) _ (up' mW) s s0 (sr.trans (min_le_right _ _)) P.lam L
  refine ⟨_, by rw [fe]; exact (dX me 0).hasDerivAt, ?_⟩
  refine (le_of_eq ?_).trans k
  congr 1
  change _ = P.lam * z s (T.rot γ⁻¹ V) (T.rot γ⁻¹ W) + L (Z s (T.rot γ⁻¹ V) (T.rot γ⁻¹ W))
  rw [zZ, ← hc _ me, F_zero]
  congr 1
  have dr (V : T.L) : T.der 2 (T.rot γ⁻¹ V) = T.rot γ⁻¹ (∑ μ, (η μ : ℂ) • T.der μ V) := by
    rw [der_rot RC h γ⁻¹ η e₂ (inv_turn gη) V]
    simp [e₂, Fin.sum_univ_four]
  have a1 : ∑ μ, (η μ : ℂ) • T.der μ V ∈ T.dim N :=
    Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (h.dim_mono hn (h.der_dim μ n V hV))
  have a2 : ∑ μ, (η μ : ℂ) • T.der μ W ∈ T.dim M :=
    Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (h.dim_mono hm (h.der_dim μ m W hW))
  rw [dr, dr, g, g, ar_at0, ← on gw a1 (up' hW), ← on gw (up hV) a2]
  simp only [Probe.on, ShortDistance.cAt, ShortDistance.dAt, map_smul, LinearMap.add_apply, map_add,
    LinearMap.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  push_cast
  ring

end GoT.WardProof.ArcMotion
