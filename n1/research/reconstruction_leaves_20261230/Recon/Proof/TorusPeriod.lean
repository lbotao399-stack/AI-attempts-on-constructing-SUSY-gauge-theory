import Recon.Proof.TorusPoly

/-!
# Node 8 of `TorusTranslation`: gauge invariant polynomials do not change under whole periods

For a translation by whole periods the moved configuration is the old one, turned by one transition matrix `w`, and no site of the period moves. The
polynomials of the turned configuration are those of the old one, turned by `w`.
-/

noncomputable section
namespace Recon.Torus
open LatticeDag LatticeDag.Split LatticeGap LatticeGap.Xi GoT LatticeMove
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01

variable {n : ℕ} [NeZero n]

/-- The configuration turned by a constant matrix. -/
def cj {k : ℕ} (w : SU2) (U : Config k) : Config k := fun l => w * U l * w⁻¹

/-! ## Values on a turned configuration -/

theorem adjc_mul (u v : SU2) (a b : Fin 3) : adjColor (u * v) a b = ∑ c, adjColor u a c * adjColor v c b := by
  have h := congrFun (congrFun (adjoint_mul u v) a) b
  simp only [adMatrix, Matrix.mul_apply] at h
  exact_mod_cast h

theorem adjc_inv (u : SU2) (a b : Fin 3) : adjColor u⁻¹ a b = adjColor u b a := by
  have h := congrFun (congrFun (adjoint_inverse u) a) b
  simp only [adMatrix, Matrix.star_apply, Complex.star_def, Complex.conj_ofReal] at h
  exact_mod_cast h

/-- A diagonal matrix of signs. -/
def IsSgn (u : SU2) : Prop := ∀ a b, (a ≠ b → adjColor u a b = 0) ∧ adjColor u a a ^ 2 = 1

theorem IsSgn.sq {w : SU2} (hw : IsSgn w) (b : Fin 3) : (adjColor w b b : ℂ) * (adjColor w b b : ℂ) = 1 := by
  exact_mod_cast (_root_.sq (adjColor w b b)) ▸ (hw b b).2

theorem IsSgn.mul {u : SU2} (hu : IsSgn u) (v : SU2) (a b : Fin 3) : adjColor (u * v) a b = adjColor u a a * adjColor v a b := by
  rw [adjc_mul, Finset.sum_eq_single a (fun c _ hc => by rw [(hu a c).1 hc.symm, zero_mul]) (by simp)]

theorem adj_cj {w : SU2} (hw : IsSgn w) (u : SU2) (a b : Fin 3) :
    adjColor (w * u * w⁻¹) a b = adjColor w a a * adjColor w b b * adjColor u a b := by
  rw [mul_assoc, hw.mul, adjc_mul, Finset.sum_eq_single b]
  · rw [adjc_inv]; ring
  · intro c _ hc; rw [adjc_inv, (hw b c).1 hc.symm, mul_zero]
  · simp

theorem edge_cj {k : ℕ} [NeZero k] (w : SU2) (U : Config k) (x : Site k) (s : Step) :
    edge (cj w U) x s = fundamental w * edge U x s * star (fundamental w) := by
  unfold edge cj
  split <;> simp only [fund_mul, fund_inv, star_mul, star_star, mul_assoc]

theorem holonomy_cj {k : ℕ} [NeZero k] (w : SU2) (U : Config k) (x : Site k) (ss : List Step) :
    holonomy (cj w U) x ss = fundamental w * holonomy U x ss * star (fundamental w) := by
  induction ss generalizing x with
  | nil => simp only [holonomy, mul_one, fund_unitaryR]
  | cons s ss ih =>
    simp only [holonomy, ih, edge_cj]
    calc _ = fundamental w * edge U x s * (star (fundamental w) * fundamental w) * holonomy U (move x s) ss * star (fundamental w) := by
          simp only [mul_assoc]
      _ = _ := by rw [fund_unitaryL]; simp only [mul_assoc, mul_one, one_mul]

theorem clover_cj {k : ℕ} [NeZero k] (w : SU2) (U : Config k) (x : Site k) (ρ σ : Fin 4) :
    clover (cj w U) x ρ σ = fundamental w * clover U x ρ σ * star (fundamental w) := by
  simp only [clover, holonomy_cj, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, star_mul, star_star, mul_assoc]

/-- The adjoint action on a generator. -/
theorem basis_turn {w : SU2} (hw : IsSgn w) (a : Fin 3) :
    star (fundamental w) * colorBasis a * fundamental w = (adjColor w a a : ℂ) • colorBasis a := by
  have h := adjoint_expand w⁻¹ a
  rw [fund_inv, star_star] at h
  rw [h, Finset.sum_eq_single a]
  · rw [adjc_inv]
  · intro b _ hb; rw [adjc_inv, (hw a b).1 hb.symm]; simp
  · simp

theorem curvature_cj {k : ℕ} [NeZero k] {w : SU2} (hw : IsSgn w) (U : Config k) (x : Site k) (ρ σ : Fin 4) (a : Fin 3) :
    curvatureCoord (cj w U) x ρ σ a = adjColor w a a * curvatureCoord U x ρ σ a := by
  have h : Matrix.trace (physicalGenerator a * (fundamental w * clover U x ρ σ * star (fundamental w))) =
      (adjColor w a a : ℂ) * Matrix.trace (physicalGenerator a * clover U x ρ σ) := by
    calc _ = (-1 / 2 : ℂ) * Matrix.trace (star (fundamental w) * colorBasis a * fundamental w * clover U x ρ σ) := by
          rw [physicalGenerator, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm]
          simp only [mul_assoc]
      _ = _ := by
          rw [basis_turn hw, physicalGenerator, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
          ring
  rw [curvatureCoord, curvatureCoord, clover_cj, traceReal, traceReal, h, Complex.re_ofReal_mul]; ring

theorem colorDiff_cj {k : ℕ} [NeZero k] {w : SU2} (hw : IsSgn w) (U : Config k) (μ : Fin 4) (v : Site k → Fin 3 → ℂ) :
    colorDiff (cj w U) μ (fun x a => (adjColor w a a : ℂ) * v x a) = fun x a => (adjColor w a a : ℂ) * colorDiff U μ v x a := by
  funext x a
  have s := hw.sq
  have e1 : ∑ b, (adjColor w a a : ℂ) * (adjColor w b b : ℂ) * (adjColor (U (x, μ)) a b : ℂ) * ((adjColor w b b : ℂ) * v (advance x μ) b) =
      (adjColor w a a : ℂ) * ∑ b, (adjColor (U (x, μ)) a b : ℂ) * v (advance x μ) b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    linear_combination ((adjColor w a a : ℂ) * (adjColor (U (x, μ)) a b : ℂ) * v (advance x μ) b) * s b
  have e2 : ∑ b, (adjColor w b b : ℂ) * (adjColor w a a : ℂ) * (adjColor (U (retreat x μ, μ)) b a : ℂ) * ((adjColor w b b : ℂ) * v (retreat x μ) b) =
      (adjColor w a a : ℂ) * ∑ b, (adjColor (U (retreat x μ, μ)) b a : ℂ) * v (retreat x μ) b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    linear_combination ((adjColor w a a : ℂ) * (adjColor (U (retreat x μ, μ)) b a : ℂ) * v (retreat x μ) b) * s b
  simp only [colorDiff, cj, adj_cj hw, Complex.ofReal_mul]
  rw [e1, e2]; ring

theorem colorDiffs_cj {k : ℕ} [NeZero k] {w : SU2} (hw : IsSgn w) (U : Config k) (ds : List (Fin 4)) (v : Site k → Fin 3 → ℂ) :
    ds.foldr (colorDiff (cj w U)) (fun x a => (adjColor w a a : ℂ) * v x a) = fun x a => (adjColor w a a : ℂ) * ds.foldr (colorDiff U) v x a := by
  induction ds with
  | nil => rfl
  | cons μ ds ih => rw [List.foldr_cons, ih, colorDiff_cj hw, List.foldr_cons]

theorem coverShift_cj {k : ℕ} [NeZero k] {w : SU2} (hw : IsSgn w) (U : Config k) (μ : Fin 4) (i j : Slot k) : Magnetic.coverShift (cj w U) μ i j =
    (adjColor w i.2.2 i.2.2 : ℂ) * (adjColor w j.2.2 j.2.2 : ℂ) * Magnetic.coverShift U μ i j := by
  unfold Magnetic.coverShift cj
  split
  · rw [adj_cj hw, Complex.ofReal_mul, Complex.ofReal_mul]
  · rw [mul_zero]

theorem coverDiffs_cj {k : ℕ} [NeZero k] {w : SU2} (hw : IsSgn w) (U : Config k) (ds : List (Fin 4)) (i j : Slot k) :
    Magnetic.coverDiffs (cj w U) ds i j =
      (adjColor w i.2.2 i.2.2 : ℂ) * (adjColor w j.2.2 j.2.2 : ℂ) * Magnetic.coverDiffs U ds i j := by
  have s := hw.sq
  unfold Magnetic.coverDiffs
  induction ds generalizing i with
  | nil =>
    rw [List.foldr_nil, List.foldr_nil]
    by_cases h : i = j
    · subst h; rw [s, one_mul]
    · rw [Matrix.one_apply_ne h, mul_zero]
  | cons μ ds ih =>
    rw [List.foldr_cons, List.foldr_cons, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ih]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply, coverShift_cj hw, star_mul', Complex.star_def, Complex.conj_ofReal,
      smul_eq_mul]
    linear_combination ((adjColor w i.2.2 i.2.2 : ℂ) * (adjColor w j.2.2 j.2.2 : ℂ) * ((1 / 2 : ℂ) * (Magnetic.coverShift U μ i l -
      (starRingEnd ℂ) (Magnetic.coverShift U μ l i))) * List.foldr (fun μ M => ((1 / 2 : ℂ) • (Magnetic.coverShift U μ -
        star (Magnetic.coverShift U μ))) * M) 1 ds l j) * s l.2.2

/-! ## Whole periods -/

omit [NeZero n] in
/-- Conjugations by two transition matrices commute. -/
theorem twist_comm (y z : Site (2 * n)) (V : SU2) : Magnetic.twist y * (Magnetic.twist z * V * (Magnetic.twist z)⁻¹) * (Magnetic.twist y)⁻¹ =
    Magnetic.twist z * (Magnetic.twist y * V * (Magnetic.twist y)⁻¹) * (Magnetic.twist z)⁻¹ := by
  simp only [twist_tw, tw_conj, Bool.xor_comm]

theorem lift_cj (z : Site (2 * n)) (U : Config n) : Magnetic.lift (cj (Magnetic.twist z) U) = cj (Magnetic.twist z) (Magnetic.lift U) :=
  funext fun l => twist_comm l.1 z _

theorem cls_period (q : ℤ) : cls n (n * q) = 0 := by
  apply Fin.ext
  simp [cls]

theorem shift_period (q : Fin 4 → ℤ) (x : Site n) : shiftSite (fun μ => n * q μ) x = x :=
  site_ext fun μ => by rw [coord_shift, cls_period, add_zero]

/-- The transition matrix of a translation by whole periods. -/
def pmat (n : ℕ) [NeZero n] (q : Fin 4 → ℤ) : SU2 := Magnetic.twist (shiftSite (fun μ => n * q μ) (Magnetic.embed (0 : Site n)))

theorem copy_period (q : ℤ) (i : Fin n) : n ≤ (Magnetic.reduce (2 * n) i + cls (2 * n) (n * q)).val ↔ n ≤ (cls (2 * n) (n * q)).val := by
  have h : (cls (2 * n) (n * q)).val % n = 0 := by
    have := congrArg Fin.val (reduce_cls (n := n) (n * q))
    rwa [cls_period, Fin.val_zero] at this
  have l := (cls (2 * n) (n * q)).2
  have li := i.2
  have e : (cls (2 * n) (n * q)).val = 0 ∨ (cls (2 * n) (n * q)).val = n := by
    rcases Nat.lt_or_ge (cls (2 * n) (n * q)).val n with p | p
    · left; rwa [Nat.mod_eq_of_lt p] at h
    · right; rw [Nat.mod_eq_sub_mod p, Nat.mod_eq_of_lt (by omega)] at h; omega
  rw [Fin.val_add, LatticeDag.Periodic.embed_val, Nat.mod_eq_of_lt (by omega)]
  omega

theorem twist_period (q : Fin 4 → ℤ) (x : Site n) : Magnetic.twist (shiftSite (fun μ => n * q μ) (Magnetic.embed x)) = pmat n q := by
  have e : ∀ x : Site n, Magnetic.twist (shiftSite (fun μ => n * q μ) (Magnetic.embed x)) =
      (if n ≤ (cls (2 * n) (n * q 1)).val then Magnetic.omega1 else 1) * (if n ≤ (cls (2 * n) (n * q 0)).val then Magnetic.omega0 else 1) := by
    intro x
    change (if n ≤ (Magnetic.reduce (2 * n) x.2.1 + cls (2 * n) (n * q 1)).val then _ else _) *
      (if n ≤ (Magnetic.reduce (2 * n) x.1 + cls (2 * n) (n * q 0)).val then _ else _) = _
    simp only [copy_period]
  rw [pmat, e, e]

theorem cmove_period (q : Fin 4 → ℤ) (U : Config n) : cmove (fun μ => n * q μ) U = cj (pmat n q) U := by
  funext l
  change Magnetic.twist (shiftSite _ (Magnetic.embed l.1)) * U (Magnetic.fold (shiftSite _ (Magnetic.embed l.1)), l.2) *
    (Magnetic.twist (shiftSite _ (Magnetic.embed l.1)))⁻¹ = _
  rw [twist_period, fold_shift, LatticeDag.Periodic.fold_embed, shift_period]
  rfl

theorem csub_period (q : Fin 4 → ℤ) (x : Site n) (α : Fin 4) (a : Fin 3) : csub (fun μ => n * q μ) (FreeAlgebra.ι ℂ ((x, α, a) : Slot n)) =
    (adjColor (pmat n q) a a : ℂ) • FreeAlgebra.ι ℂ ((x, α, a) : Slot n) := by
  rw [csub_ι]
  change (adjColor (Magnetic.twist (shiftSite _ (Magnetic.embed x))) a a : ℂ) • FreeAlgebra.ι ℂ ((shiftSite _ x, α, a) : Slot n) = _
  rw [twist_period, shift_period]

theorem factor_period (q : Fin 4 → ℤ) (U : Config n) (y : Site (2 * n)) (l : Letter) (a : Fin 3) :
    csub (fun μ => n * q μ) (Magnetic.down (Magnetic.coverFactor (Magnetic.lift (cj (pmat n q) U)) y (l, a))) =
      (adjColor (pmat n q) a a : ℂ) • Magnetic.down (Magnetic.coverFactor (Magnetic.lift U) y (l, a)) := by
  have hw : IsSgn (pmat n q) := fun a b => twistDiag n _ a b
  have s := hw.sq
  have e : Magnetic.lift (cj (pmat n q) U) = cj (pmat n q) (Magnetic.lift U) := lift_cj _ U
  rw [e]
  cases l with
  | curv ds ρ σ =>
    simp only [Magnetic.coverFactor, factorAt, AlgHom.commutes, curvature_cj hw, Complex.ofReal_mul]
    rw [colorDiffs_cj hw (Magnetic.lift U) ds fun y b => (curvatureCoord (Magnetic.lift U) y ρ σ b : ℂ), map_mul, Algebra.smul_def]
  | gluino ds α =>
    simp only [Magnetic.coverFactor, row, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨z, β, b⟩ := i
    rw [down_ι, map_smul, csub_period, coverDiffs_cj hw, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    linear_combination ((adjColor (pmat n q) a a : ℂ) * Magnetic.coverDiffs (Magnetic.lift U) ds (y, α, a) (z, β, b) * (ysgn z b : ℂ)) * s b

/-- **Node 8.** -/
theorem polyPeriod : PolyPeriod := by
  intro n _ q a U y P hu
  have hw : IsSgn (pmat n q) := fun a b => twistDiag n _ a b
  have : (csub fun μ => n * q μ).comp (Magnetic.polyAt a (cj (pmat n q) U) y) = (Magnetic.polyAt a U y).comp (turn (pmat n q)) := by
    refine FreeAlgebra.hom_ext (funext fun p => ?_)
    obtain ⟨l, c⟩ := p
    simp only [Function.comp_apply, AlgHom.comp_apply, turn, Magnetic.polyAt, FreeAlgebra.lift_ι_apply, map_smul, map_sum]
    rw [Finset.sum_eq_single c, factor_period, smul_comm]
    · intro b _ hb; rw [(hw c b).1 hb.symm]; simp
    · simp
  rw [polyMove, cmove_period]
  exact (DFunLike.congr_fun this P).trans (by rw [AlgHom.comp_apply, hu])

example : PolyPeriod := polyPeriod

end Recon.Torus
#print axioms Recon.Torus.polyPeriod
