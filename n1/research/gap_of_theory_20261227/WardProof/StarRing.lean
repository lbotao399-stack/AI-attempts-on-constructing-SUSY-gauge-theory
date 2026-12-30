import GoT.Stmt.AdjointAlgebra
import GoT.Stmt.CondensateSquare
import GoT.Stmt.VacuumValue
import WardLib.LabelBasics
import WardDag.StarRing
/-! Q-c: the adjoint of a short-distance expansion is one, with the two points exchanged and
reflected in Euclidean time. The adjoint of the chiral ring relation follows, for `φ̄` and `Q_1`. -/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology
namespace GoT.WardProof.StarRing
open GoT WardLib
open Theory

/-- Reflection of Euclidean time. -/
def refl (x : E4) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => if μ = 0 then -x 0 else x μ

theorem refl_zero {x : E4} (h : x 0 = 0) : refl x = x := by
  ext μ
  change (if μ = 0 then -x 0 else x μ) = x μ
  split_ifs with e
  · subst e; rw [h, neg_zero]
  · rfl

theorem refl_norm (x : E4) : ‖refl x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, refl]

theorem refl_dist (x y : E4) : dist (refl x) (refl y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← refl_norm (x - y)]
  congr 1
  ext μ
  change (if μ = 0 then -x 0 else x μ) - (if μ = 0 then -y 0 else y μ) = if μ = 0 then -(x 0 - y 0) else x μ - y μ
  split_ifs <;> ring

theorem refl_cont : Continuous refl := by
  unfold refl
  refine (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun μ => ?_)
  split_ifs <;> fun_prop

theorem refl_ne {x y : E4} (h : x ≠ y) : refl y ≠ refl x := fun e => h (by
  have := refl_dist y x
  rw [e, dist_self] at this
  exact (dist_eq_zero.mp this.symm).symm)

theorem refl_shape {κ r : ℝ} {x y : E4} (h : (x, y) ∈ Shape κ r) : (refl y, refl x) ∈ Shape κ r := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨refl_ne a, by simpa [refl_dist, dist_comm] using b,
    by simpa [refl_dist, refl_norm, dist_comm] using d, by simpa [refl_dist, refl_norm, dist_comm] using c⟩

theorem euc_refl (x : E4) : euc (refl x) = -(euc x)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euc, refl, tm, pauli, Fin.sum_univ_four, Matrix.conjTranspose_apply, Complex.ext_iff]

/-- Entrywise conjugate. -/
def bar (A : SL2) : SL2 := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A
theorem bar_val (A : SL2) : (bar A).1 = A.1.map conj := rfl

theorem bar_unitary {A : SL2} (h : A.1 ∈ unitary M2) : (bar A).1 ∈ unitary M2 := by
  have e : (bar A).1 = (A.1ᴴ)ᵀ := by ext i j; rfl
  have k := unitary.star_mem h
  rw [unitary.mem_iff] at k ⊢
  simp only [star_eq_conjTranspose, conjTranspose_conjTranspose] at k
  rw [e, star_eq_conjTranspose]
  have t : ((A.1ᴴ)ᵀ)ᴴ = A.1ᵀ := by ext i j; simp
  rw [t, ← transpose_mul, ← transpose_mul, k.1, k.2, transpose_one]
  exact ⟨rfl, rfl⟩

theorem euc_move {A B : SL2} {x x' : E4} (h : euc x' = A.1 * euc x * B.1ᵀ) :
    euc (refl x') = (bar B).1 * euc (refl x) * (bar A).1ᵀ := by
  rw [euc_refl, euc_refl, h, conjTranspose_mul, conjTranspose_mul]
  have a : (B.1ᵀ)ᴴ = (bar B).1 := by ext i j; rfl
  have b : A.1ᴴ = (bar A).1ᵀ := by ext i j; rfl
  rw [a, b]
  simp [Matrix.mul_assoc]

variable {T : Theory}

theorem adj_real (h : Core T) (V) {x : E4} {f : ℕ → Test} (hf : ShrinksTo x f) (j) (v w : T.U.smooth) :
    ⟪(w : T.H), (T.field V (f j) v : T.H)⟫_ℂ = ⟪(T.field (T.star V) (f j) w : T.H), (v : T.H)⟫_ℂ :=
  h.field_star V (f j) (f j) (fun y => by
    apply Complex.ext <;> simp [((hf j).1 y).2]) v w

theorem adj_real' (h : Core T) (V) {x : E4} {f : ℕ → Test} (hf : ShrinksTo x f) (j) (v w : T.U.smooth) :
    ⟪(T.field V (f j) v : T.H), (w : T.H)⟫_ℂ = ⟪(v : T.H), (T.field (T.star V) (f j) w : T.H)⟫_ℂ := by
  rw [← inner_conj_symm, adj_real h V hf, inner_conj_symm]

/-- `V ↦ conj (ℓ V*)`. -/
def cl (ℓ : T.L →ₗ[ℂ] ℂ) : T.L →ₗ[ℂ] ℂ where
  toFun V := conj (ℓ (T.star V))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem cl_star (ℓ : T.L →ₗ[ℂ] ℂ) (V) :
    ℓ (T.star V) = conj (cl ℓ V) := by simp [cl]

/-- The adjoint expansion. -/
def starExp (h : Core T) (AA : Stmt.AdjointAlgebra) {n m : ℕ} (S : T.ShortDistance m n) :
    T.ShortDistance n m where
  order := S.order
  weight := S.weight
  δ := S.δ
  δ_pos := S.δ_pos
  c x y := LinearMap.mk₂ ℂ (fun V W => conj (S.c (refl y) (refl x) (T.star W) (T.star V)))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  D x y := LinearMap.mk₂ ℂ (fun V W => T.star (S.D (refl y) (refl x) (T.star W) (T.star V)))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  D_mem x y V hV W hW := h.star_dim _ _ (S.D_mem _ _ _ (h.star_dim _ _ hW) _ (h.star_dim _ _ hV))
  r₀ := S.r₀
  r₀_pos := S.r₀_pos
  remainder κ V hV W hW := by
    obtain ⟨C, hC⟩ := S.remainder κ _ (h.star_dim _ _ hW) _ (h.star_dim _ _ hV)
    refine ⟨C, fun x y sh x0 y0 f g e hf hg he v w s s0 => ?_⟩
    have sh' := refl_shape sh
    rw [refl_zero x0, refl_zero y0] at sh'
    filter_upwards [hC y x sh' y0 x0 g f e hg hf he w v s s0] with j hj
    rw [dist_comm y x] at hj
    simp only [LinearMap.mk₂_apply, refl_zero x0, refl_zero y0]
    refine le_trans (le_of_eq ?_) (hj.trans (le_of_eq (by ring)))
    rw [← norm_inner_symm]
    congr 1
    simp only [Submodule.coe_sub, Submodule.coe_smul, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right]
    have ss := (AA T h).1
    rw [adj_real' h V hf, adj_real' h W hg, adj_real' h _ he, ss, conj_conj]
  growth κ V hV W hW ℓ := by
    obtain ⟨C, K, hC⟩ := S.growth κ _ (h.star_dim _ _ hW) _ (h.star_dim _ _ hV) (cl ℓ)
    refine ⟨C, K, fun x y sh => ?_⟩
    have k := hC _ _ (refl_shape sh)
    rw [refl_dist, dist_comm] at k
    refine ⟨(RCLike.norm_conj _).trans_le k.1, ?_⟩
    change ‖ℓ (T.star _)‖ ≤ _
    rw [cl_star, RCLike.norm_conj]
    exact k.2
  continuous κ V hV W hW ℓ := by
    obtain ⟨a, b⟩ := S.continuous κ _ (h.star_dim _ _ hW) _ (h.star_dim _ _ hV) (cl ℓ)
    have g : ContinuousOn (fun p : E4 × E4 => (refl p.2, refl p.1)) (Shape κ (S.r₀ κ)) :=
      ((refl_cont.comp continuous_snd).prodMk (refl_cont.comp continuous_fst)).continuousOn
    have mt : Set.MapsTo (fun p : E4 × E4 => (refl p.2, refl p.1)) (Shape κ (S.r₀ κ))
      (Shape κ (S.r₀ κ)) := fun p hp => refl_shape hp
    exact ⟨(continuous_conj.comp_continuousOn (a.comp g mt)).congr fun p _ => rfl,
      (continuous_conj.comp_continuousOn (b.comp g mt)).congr fun p _ => cl_star ℓ _⟩
  covariant A B hA hB x y x' y' hx hy V hV W hW := by
    obtain ⟨-, -, -, -, sr⟩ := AA T h
    have k := S.covariant (bar B) (bar A) (bar_unitary hB) (bar_unitary hA) _ _ _ _
      (euc_move hy) (euc_move hx) _ (h.star_dim _ _ hW) _ (h.star_dim _ _ hV)
    simp only [LinearMap.mk₂_apply]
    rw [sr A B (bar A) (bar B) V rfl rfl, sr A B (bar A) (bar B) W rfl rfl, k.1, k.2]
    refine ⟨rfl, ?_⟩
    rw [sr (bar B) (bar A) B A _ (by ext i j; simp [bar_val]) (by ext i j; simp [bar_val])]

/-- The mirror image of `LeftScalar`: invariant under dotted rotations, undotted weight `n/2`. -/
def RightScalar (T : Theory) (n : ℕ) (B : T.L) : Prop :=
  (∀ A, T.rot (1, A) B = B) ∧ ∀ (z : ℂ) (D : SL2), D.1 = !![z, 0; 0, z⁻¹] →
    T.rot (D, 1) B = z ^ n • B

/-- `RingRelation` of `got_ring`, with the invariance clause, for the constant `ξ`. -/
def Ring1 (S : T.ShortDistance 6 6) (ξ : ℂ) (Y E : ℝ → T.L) (δ : ℝ) (K : ℕ) : Prop := 0 < δ ∧
    (∀ s, Y s ∈ T.dim 11 ∧ T.LeftScalar 1 (Y s)) ∧
    (∀ s, 0 < s → S.D (pair s) (-pair s) T.φ T.φ - T.δb 0 (Y s) - E s ∈ T.nonscalar) ∧
    (∀ s, 0 < s → ∀ g, T.rot g (T.δb 0 (Y s) + E s) = T.δb 0 (Y s) + E s) ∧
    (∃ C, ∀ s, 0 < s → s ≤ 1 → ‖S.c (pair s) (-pair s) T.φ T.φ - ξ‖ ≤ C * s ^ δ) ∧
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ s, 0 < s → s ≤ 1 →
      ‖ℓ (E s)‖ ≤ C * s ^ δ ∧ ‖ℓ (Y s)‖ ≤ C / s ^ K

/-- The mirror image: `φ̄ φ̄ = ξ + Q_1 Y + O(s^δ)`, same order of the points. -/
def Ring2 (S : T.ShortDistance 6 6) (ξ : ℂ) (Y E : ℝ → T.L) (δ : ℝ) (K : ℕ) : Prop := 0 < δ ∧
    (∀ s, Y s ∈ T.dim 11 ∧ RightScalar T 1 (Y s)) ∧
    (∀ s, 0 < s → S.D (pair s) (-pair s) T.φb T.φb - T.δ 0 (Y s) - E s ∈ T.nonscalar) ∧
    (∀ s, 0 < s → ∀ g, T.rot g (T.δ 0 (Y s) + E s) = T.δ 0 (Y s) + E s) ∧
    (∃ C, ∀ s, 0 < s → s ≤ 1 → ‖S.c (pair s) (-pair s) T.φb T.φb - ξ‖ ≤ C * s ^ δ) ∧
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ s, 0 < s → s ≤ 1 →
      ‖ℓ (E s)‖ ≤ C * s ^ δ ∧ ‖ℓ (Y s)‖ ≤ C / s ^ K

theorem star_nonscalar (AA : Stmt.AdjointAlgebra) (h : Core T) {V : T.L} (hV : V ∈ T.nonscalar) :
    T.star V ∈ T.nonscalar := by
  obtain ⟨-, -, -, -, sr⟩ := AA T h
  refine Submodule.span_induction (p := fun V _ => T.star V ∈ T.nonscalar) ?_ ?_ ?_ ?_ hV
  · rintro _ ⟨⟨A, B⟩, W, rfl⟩
    rw [map_sub, sr A B (bar A) (bar B) W rfl rfl]
    exact Submodule.subset_span ⟨_, _, rfl⟩
  · show T.star 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ ha

theorem rot_nonscalar (g : SL2 × SL2) {V : T.L} (hV : V ∈ T.nonscalar) : T.rot g V ∈ T.nonscalar := by
  have : T.rot g V - V ∈ T.nonscalar := Submodule.subset_span ⟨g, V, rfl⟩
  simpa using Submodule.add_mem _ this hV

/-- `x ↦ -x` is the rotation `(-1, 1)`. -/
theorem swap_points (S : T.ShortDistance 6 6) (h : Core T) (x : E4) :
    S.c (-x) x T.φ T.φ = S.c x (-x) T.φ T.φ ∧
      S.D (-x) x T.φ T.φ = T.rot (-1, 1) (S.D x (-x) T.φ T.φ) := by
  have en (x : E4) : euc (-x) = (-1 : SL2).1 * euc x * (1 : SL2).1ᵀ := by
    simp [euc, Matrix.SpecialLinearGroup.coe_neg]
  have k := S.covariant (-1) 1 (by simp [Matrix.SpecialLinearGroup.coe_neg, unitary.mem_iff]) (by simp [unitary.mem_iff])
    x (-x) (-x) x (en x) (by simpa using en (-x)) T.φ h.φ_dim.1 T.φ h.φ_dim.1
  rwa [(h.φ_scalar _).1] at k

theorem star_ring (h : Core T) (AA : Stmt.AdjointAlgebra) (S : T.ShortDistance 6 6) {ξ Y E δ K}
    (H : Ring1 S ξ Y E δ K) : ∃ c : ℂ, c ≠ 0 ∧ T.star T.φ = c • T.φb ∧
      Ring2 (starExp h AA S) (c⁻¹ ^ 2 * conj ξ) (fun s => c⁻¹ ^ 2 • T.star (T.par (Y s)))
        (fun s => c⁻¹ ^ 2 • T.star (E s)) δ K := by
  obtain ⟨ss, -, -, sd, sr⟩ := AA T h
  obtain ⟨c, hc⟩ := h.φ_star
  have c0 : c ≠ 0 := by
    rintro rfl
    have z : T.φ = 0 := by rw [← ss T.φ, hc, zero_smul, map_zero]
    exact h.F_ne (by simp [F, lam, z])
  have sb : T.star T.φb = conj c⁻¹ • T.φ := by
    have k : T.φb = c⁻¹ • T.star T.φ := by rw [hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
    rw [k, LinearMap.map_smulₛₗ, ss]
  have r0 (s : ℝ) : refl (pair s) = pair s := refl_zero (by simp [pair])
  have r1 (s : ℝ) : refl (-pair s) = -pair s := refl_zero (by simp [pair])
  have cv (s) : (starExp h AA S).c (pair s) (-pair s) T.φb T.φb =
      c⁻¹ ^ 2 * conj (S.c (pair s) (-pair s) T.φ T.φ) := by
    simp only [starExp, LinearMap.mk₂_apply, r0, r1, sb, map_smul, LinearMap.smul_apply, smul_eq_mul,
      map_mul, conj_conj, (swap_points S h _).1]
    ring
  have dv (s) : (starExp h AA S).D (pair s) (-pair s) T.φb T.φb =
      c⁻¹ ^ 2 • T.star (T.rot (-1, 1) (S.D (pair s) (-pair s) T.φ T.φ)) := by
    simp only [starExp, LinearMap.mk₂_apply, r0, r1, sb, map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, (swap_points S h _).2, smul_smul]
    ring_nf
    rw [map_pow, conj_conj]
  have dY (V) : T.δ 0 (c⁻¹ ^ 2 • T.star (T.par V)) = c⁻¹ ^ 2 • T.star (T.δb 0 V) := by
    rw [map_smul, (sd 0 V).2]
  obtain ⟨δ0, hY, hD, hR, ⟨C, hC⟩, hE⟩ := H
  refine ⟨c, c0, hc, δ0, fun s => ⟨?_, fun A => ?_, fun z D hz => ?_⟩, fun s s0 => ?_, fun s s0 g => ?_,
    ⟨‖c⁻¹ ^ 2‖ * C, fun s s0 s1 => ?_⟩, fun ℓ => ?_⟩
  · exact Submodule.smul_mem _ _ (h.star_dim _ _ (h.rot_dim _ _ _ (hY s).1))
  · rw [map_smul]
    have k := sr (bar A) 1 A 1 (T.par (Y s)) (by ext i j; simp [bar_val]) (by ext i j; simp [Matrix.one_apply, apply_ite])
    rw [← par_rot, (hY s).2.1] at k
    rw [← k]
  · rw [map_smul]
    have k := sr 1 (bar D) 1 D (T.par (Y s)) (by ext i j; simp [Matrix.one_apply, apply_ite]) (by ext i j; simp [bar_val])
    rw [← par_rot, (hY s).2.2 (conj z) (bar D) (by
      rw [bar_val, hz]; ext i j; fin_cases i <;> fin_cases j <;> simp), map_smul,
      LinearMap.map_smulₛₗ] at k
    rw [← k, map_pow, conj_conj, smul_comm]
  · rw [dv, dY, ← smul_sub, ← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have k := star_nonscalar AA h (rot_nonscalar (-1, 1) (hD s s0))
    rwa [sub_sub, map_sub, hR s s0, map_sub, map_add, ← sub_sub] at k
  · obtain ⟨A, B⟩ := g
    rw [dY, ← smul_add, ← map_add, map_smul]
    have k := sr (bar B) (bar A) B A (T.δb 0 (Y s) + E s) (by ext i j; simp [bar_val]) (by ext i j; simp [bar_val])
    rw [hR s s0] at k
    rw [← k]
  · rw [cv, ← mul_sub, ← map_sub, norm_mul, RCLike.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC s s0 s1) (norm_nonneg _)
  · obtain ⟨C, hC⟩ := hE (cl ℓ)
    obtain ⟨C', hC'⟩ := hE ((cl ℓ).comp T.par)
    refine ⟨‖c⁻¹ ^ 2‖ * max C C', fun s s0 s1 => ?_⟩
    have p1 : 0 ≤ s ^ δ := Real.rpow_nonneg s0.le _
    have p2 : 0 < s ^ K := pow_pos s0 _
    simp only [map_smul, cl_star, smul_eq_mul, norm_mul, RCLike.norm_conj, mul_assoc, mul_div_assoc]
    refine ⟨mul_le_mul_of_nonneg_left ((hC s s0 s1).1.trans ?_) (norm_nonneg _),
      mul_le_mul_of_nonneg_left ((hC' s s0 s1).2.trans ?_) (norm_nonneg _)⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) p1
    · exact div_le_div_of_nonneg_right (le_max_right _ _) p2.le


/-- A smooth compactly supported function is a test function. -/
def toTest {f : E4 → ℂ} (h₁ : HasCompactSupport f) (h₂ : ContDiff ℝ ∞ f) : Test where
  toFun := f
  smooth' := h₂
  decay' k n := by
    have hg₁ : Continuous fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ :=
      (continuous_norm.pow k).mul (h₂.continuous_iteratedFDeriv (m := n) (mod_cast le_top)).norm
    have hg₂ : HasCompactSupport fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ :=
      (h₁.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    obtain ⟨x₀, hx₀⟩ := hg₁.exists_forall_ge_of_hasCompactSupport hg₂
    exact ⟨_, hx₀⟩

theorem exists_test : ∃ h : Test, ∫ x, h x ≠ 0 := by
  let b : ContDiffBump (0 : E4) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : E4 → ℂ := fun x => (b x : ℂ)
  have hc : HasCompactSupport f := b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have hs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨toTest hc hs, ?_⟩
  have e : ∫ x, (toTest hc hs) x = ((∫ x, b x : ℝ) : ℂ) := by
    exact integral_ofReal (𝕜 := ℂ) (f := fun x => b x)
  rw [e]
  exact_mod_cast b.integral_pos.ne'

end GoT.WardProof.StarRing

namespace GoT
open WardLib WardProof.StarRing in
theorem WardProof.StarRing (AA : Stmt.AdjointAlgebra) (CS : Stmt.CondensateSquare) (VV : Stmt.VacuumValue) :
    Ward.StarRing := fun T h => by
  obtain ⟨S, ξ, Y, E, δ, K, hr⟩ := h.ring
  obtain ⟨c, c0, hc, H⟩ := star_ring h AA S (ξ := ξ) (Y := Y) (E := E) (δ := δ) (K := K) hr
  obtain ⟨v0, v00, hv0⟩ := h.condensate
  obtain ⟨vev, e, -, -, -, st⟩ := VV T h
  have sq := CS T h S ξ v0 ⟨Y, E, δ, K, hr⟩ hv0
  have ev : vev T.φ = v0 := by
    obtain ⟨f, hf⟩ := exists_test
    have := (e T.φ f).symm.trans (hv0 f)
    exact mul_right_cancel₀ hf this
  have k := st T.φ
  rw [hc, map_smul, ev, smul_eq_mul] at k
  have k' : vev T.φb = c⁻¹ * conj v0 := by rw [← k, inv_mul_cancel_left₀ c0]
  refine ⟨starExp h AA S, vev T.φb, ?_, fun f => e _ f, ?_⟩
  · rw [k']; exact mul_ne_zero (inv_ne_zero c0) ((map_ne_zero _).mpr v00)
  · have : vev T.φb ^ 2 = c⁻¹ ^ 2 * conj ξ := by rw [k', ← sq, map_pow, mul_pow]
    rw [this]
    exact ⟨_, _, _, _, H⟩
end GoT
