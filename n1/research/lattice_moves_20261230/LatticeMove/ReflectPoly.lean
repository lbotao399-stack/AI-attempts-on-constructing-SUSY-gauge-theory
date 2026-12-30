import LatticeMove.ReflectField

/-!
# The reflected local polynomials

At a site away from the seam the value of the reflected polynomial is the mirror image of the value of the polynomial at
the reflected site, on the reflected links.
-/

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 LatticeGap LatticeDag LatticeDag.Symmetry
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LatticeMove

variable {n : ℕ} [NeZero n]

/-! ## The four leaves of the curvature -/

def srev (s : Step) : Step := (s.1, !s.2)

theorem move_srev (x : Site n) (s : Step) : move (move x s) (srev s) = x := by
  obtain ⟨ν, b⟩ := s
  cases b <;> simp [move, srev, advance_retreat, retreat_advance]

theorem retreat_comm (x : Site n) (μ ν : Fin 4) : retreat (retreat x μ) ν = retreat (retreat x ν) μ := by
  rw [← retreat_advance (retreat (retreat x μ) ν) μ, retreat_step, advance_retreat]

theorem move_comm (x : Site n) (s t : Step) : move (move x s) t = move (move x t) s := by
  obtain ⟨μ, b⟩ := s
  obtain ⟨ν, c⟩ := t
  cases b <;> cases c
  · simpa [move] using retreat_comm x μ ν
  · simpa [move] using retreat_step (μ := μ) (ν := ν) x
  · simpa [move] using (retreat_step (μ := ν) (ν := μ) x).symm
  · simpa [move] using step_comm x μ ν

theorem edge_star (U : Config n) (x : Site n) (s : Step) : star (edge U x s) = edge U (move x s) (srev s) := by
  obtain ⟨ν, b⟩ := s
  cases b <;> simp [edge, move, srev, retreat_advance]

/-- One leaf. -/
def leaf (U : Config n) (x : Site n) (s t : Step) : Mat2 := holonomy U x [s, t, srev s, srev t]

theorem leaf_star (U : Config n) (x : Site n) (s t : Step) : star (leaf U x s t) = leaf U x t s := by
  have h3 : move (move (move x s) t) (srev s) = move x t := by rw [move_comm x s t, move_srev]
  have h3' : move (move (move x t) s) (srev t) = move x s := by rw [move_comm x t s, move_srev]
  have h4 : srev (srev s) = s := by simp [srev]
  have h4' : srev (srev t) = t := by simp [srev]
  simp only [leaf, holonomy, mul_one, star_mul, h3, h3', edge_star, h4, h4', move_srev, move_comm x t s, Matrix.mul_assoc]

theorem clover_leaves (U : Config n) (x : Site n) (ρ σ : Fin 4) : clover U x ρ σ = (1/8 : ℂ) •
    ((leaf U x (ρ, true) (σ, true) - leaf U x (σ, true) (ρ, true)) + (leaf U x (σ, true) (ρ, false) - leaf U x (ρ, false) (σ, true)) +
      (leaf U x (ρ, false) (σ, false) - leaf U x (σ, false) (ρ, false)) +
      (leaf U x (σ, false) (ρ, true) - leaf U x (ρ, true) (σ, false))) := by
  rw [clover, Fin.sum_univ_four, ← leaf_star U x (ρ, true) (σ, true), ← leaf_star U x (σ, true) (ρ, false),
    ← leaf_star U x (ρ, false) (σ, false), ← leaf_star U x (σ, false) (ρ, true)]
  rfl

theorem leaf_rcfg (μ : Fin 4) (U : Config n) (x : Site n) (s t : Step) :
    leaf (rcfg μ U) x s t = leaf U (rsite μ x) (rstep μ s) (rstep μ t) := by
  have h : ∀ s : Step, rstep μ (srev s) = srev (rstep μ s) := fun s => by unfold rstep srev; split <;> simp
  rw [leaf, holonomy_rcfg]
  simp only [List.map_cons, List.map_nil, h]; rfl

theorem clover_rcfg (μ : Fin 4) (U : Config n) (x : Site n) (ρ σ : Fin 4) :
    clover (rcfg μ U) x ρ σ = sign μ [ρ, σ] • clover U (rsite μ x) ρ σ := by
  rw [clover_leaves, clover_leaves]
  simp only [leaf_rcfg, rstep]
  by_cases h : ρ = μ <;> by_cases h' : σ = μ
  · subst h; subst h'
    simp only [if_true, Bool.not_true, Bool.not_false, sign, List.count_cons, List.count_nil, beq_self_eq_true]
    rw [smul_comm]; congr 1; norm_num
  · subst h
    simp only [if_true, h', if_false, Bool.not_true, Bool.not_false, sign, List.count_cons, List.count_nil, beq_self_eq_true,
      beq_iff_eq]
    rw [smul_comm]; congr 1; norm_num; abel
  · subst h'
    simp only [if_true, h, if_false, Bool.not_true, Bool.not_false, sign, List.count_cons, List.count_nil, beq_self_eq_true,
      beq_iff_eq]
    rw [smul_comm]; congr 1; norm_num; abel
  · simp [h, h', sign]

/-- The sign as a real number. -/
def rsign (μ : Fin 4) (ds : List (Fin 4)) : ℝ := (-1) ^ ds.count μ
theorem rsign_cast (μ : Fin 4) (ds : List (Fin 4)) : ((rsign μ ds : ℝ) : ℂ) = sign μ ds := by simp [rsign, sign]

theorem curvature_rcfg (μ : Fin 4) (U : Config n) (x : Site n) (ρ σ : Fin 4) (a : Fin 3) :
    (curvatureCoord (rcfg μ U) x ρ σ a : ℂ) = sign μ [ρ, σ] * (curvatureCoord U (rsite μ x) ρ σ a : ℂ) := by
  rw [← rsign_cast, ← Complex.ofReal_mul]
  congr 1
  unfold curvatureCoord traceReal
  rw [clover_rcfg, ← rsign_cast, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-! ## Differences of the curvature -/

theorem colorDiff_smul (U : Config n) (ν : Fin 4) (c : ℂ) (v : Site n → Fin 3 → ℂ) :
    colorDiff U ν (fun x a => c * v x a) = fun x a => c * colorDiff U ν v x a := by
  funext x a
  simp only [colorDiff, mul_left_comm _ c, ← Finset.mul_sum]
  ring

theorem colorDiff_rcfg (μ ν : Fin 4) (U : Config n) (v : Site n → Fin 3 → ℂ) :
    colorDiff (rcfg μ U) ν (fun x => v (rsite μ x)) = fun x a => sign μ [ν] * colorDiff U ν v (rsite μ x) a := by
  funext x a
  by_cases h : ν = μ
  · subst h
    have s : sign ν [ν] = -1 := by simp [sign]
    simp only [colorDiff, rcfg_self, rsite_step_self, rsite_back_self, retreat_advance, adj_inv, s]
    ring
  · have s : sign μ [ν] = 1 := by simp [sign, h]
    simp only [colorDiff, rcfg_other h, rsite_step h, rsite_back h, s, one_mul]

theorem sign_cons (μ ν : Fin 4) (ds : List (Fin 4)) : sign μ (ν :: ds) = sign μ [ν] * sign μ ds := by
  unfold sign; rw [← pow_add]; congr 1; simp [List.count_cons, add_comm]

theorem colorDiffs_rcfg (μ : Fin 4) (U : Config n) (ds : List (Fin 4)) (c : ℂ) (v : Site n → Fin 3 → ℂ) :
    ds.foldr (colorDiff (rcfg μ U)) (fun x a => c * v (rsite μ x) a) =
      fun x a => sign μ ds * c * ds.foldr (colorDiff U) v (rsite μ x) a := by
  induction ds with
  | nil => simp [sign]
  | cons ν ds ih =>
    rw [List.foldr_cons, ih, colorDiff_smul, colorDiff_rcfg μ ν U (ds.foldr (colorDiff U) v), List.foldr_cons, sign_cons μ ν ds]
    funext x a; ring

theorem colorDiffs_real (U : Config n) (ds : List (Fin 4)) {v : Site n → Fin 3 → ℂ} (h : ∀ x a, star (v x a) = v x a) :
    ∀ x a, star (ds.foldr (colorDiff U) v x a) = ds.foldr (colorDiff U) v x a := by
  induction ds with
  | nil => exact h
  | cons ν ds ih =>
    intro x a
    rw [List.foldr_cons]
    have c : star (1/2 : ℂ) = 1/2 := by simp
    simp only [colorDiff, star_mul', star_sub, star_sum, ih, c, Complex.star_def, Complex.conj_ofReal]

/-! ## One factor -/

theorem mirT_eq (μ : Fin 4) : mirT (n := n) μ = siteMat μ * liftSpin (Γ μ) := rfl

/-- Moving a difference operator through the antilinear map. -/
theorem diffs_mirT (μ : Fin 4) (U : Config n) (ds : List (Fin 4)) :
    (spinDiffs (rcfg μ U) ds).map star * mirT μ = sign μ ds • (mirT μ * spinDiffs U ds) := by
  have h := Φ_diffs μ (rcfg μ U) ds
  rw [rcfg_rcfg, Φ_apply, Q_eq] at h
  rw [← Matrix.mul_smul, ← h, mirT_eq]
  calc _ = (siteMat μ * siteMat μ) * (spinDiffs (rcfg μ U) ds).map star * (siteMat μ * liftSpin (Γ μ)) := by
        rw [siteMat_sq, one_mul]
    _ = siteMat μ * ((liftSpin (Γ μ) * liftSpin ((Γ μ).map star)) * (siteMat μ * (spinDiffs (rcfg μ U) ds).map star * siteMat μ)) *
        liftSpin (Γ μ) := by rw [lift_right, one_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem mirT_mul (μ : Fin 4) (M : Op n) (x : Site n) (α : Fin 4) (a : Fin 3) (j : Slot n) :
    (mirT μ * M : Op n) (x, α, a) j = rsgn μ x * ∑ β, Γ μ α β * M (rsite μ x, β, a) j := by
  rw [mirT_eq, Matrix.mul_assoc, siteMat_left]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (rsite μ x), Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [liftSpin, rslot]
    · intro b _ hb; simp [liftSpin, rslot, Ne.symm hb]
    · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [liftSpin, rslot, Ne.symm hy]
  · simp

theorem row_smul (c : ℂ) (f : Slot n → ℂ) : (row fun i => c * f i) = c • row f := by
  simp only [row, Finset.smul_sum, smul_smul]

theorem row_sum (c : Fin 4 → ℂ) (f : Fin 4 → Slot n → ℂ) : (row fun i => ∑ β, c β * f β i) = ∑ β, c β • row (f β) := by
  simp only [row, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

theorem gluino_mir (μ : Fin 4) (U : Config n) {x : Site n} (hx : rsgn μ x = 1) (ds : List (Fin 4)) (α : Fin 4) (a : Fin 3) :
    mir (mirT μ) (row (spinDiffs (rcfg μ U) ds (rsite μ x, α, a))) =
      sign μ ds • ∑ β, Γ μ α β • row (spinDiffs U ds (x, β, a)) := by
  rw [mir_row, ← row_sum, ← row_smul]
  congr 1
  funext j
  have h := congrFun (congrFun (diffs_mirT μ U ds) (rsite μ x, α, a)) j
  rw [Matrix.smul_apply, mirT_mul, rsgn_rsite, hx, one_mul, rsite_rsite, smul_eq_mul] at h
  rw [← h, Matrix.mul_apply]
  rfl

theorem curv_mir (μ : Fin 4) (U : Config n) (x : Site n) (ds : List (Fin 4)) (ρ σ : Fin 4) (a : Fin 3) :
    star (ds.foldr (colorDiff (rcfg μ U)) (fun y b => (curvatureCoord (rcfg μ U) y ρ σ b : ℂ)) (rsite μ x) a) =
      sign μ (ρ :: σ :: ds) * ds.foldr (colorDiff U) (fun y b => (curvatureCoord U y ρ σ b : ℂ)) x a := by
  rw [colorDiffs_real _ _ fun x a => by rw [Complex.star_def, Complex.conj_ofReal]]
  have h := colorDiffs_rcfg μ U ds (sign μ [ρ, σ]) fun y b => (curvatureCoord U y ρ σ b : ℂ)
  simp only [← curvature_rcfg] at h
  rw [h]
  simp only [rsite_rsite]
  have s : sign μ (ρ :: σ :: ds) = sign μ ds * sign μ [ρ, σ] := by
    rw [sign_cons μ ρ (σ :: ds), sign_cons μ σ ds, sign_cons μ ρ [σ]]; ring
  rw [s]

/-- **A reflected polynomial at a site away from the seam.** -/
theorem polyAt_refl (μ : Fin 4) (a : ℝ) (U : Config n) {x : Site n} (hx : rsgn μ x = 1) (P : Raw) :
    polyAt a U x (refl μ P) = mir (mirT μ) (polyAt a (rcfg μ U) (rsite μ x) P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [refl_scalar, AlgHom.commutes, AlgHom.commutes, mir_scalar]
  | grade1 p =>
    obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, c⟩ := p
    · rw [refl_ι, reflFactor_curv, map_smul]
      simp only [polyAt, FreeAlgebra.lift_ι_apply, factorAt, map_smulₛₗ, mir_scalar, curv_mir, starRingEnd_apply,
        Letter.weight]
      rw [Complex.star_def, Complex.conj_ofReal, map_mul, smul_comm, ← Algebra.smul_def]
    · rw [refl_ι, reflFactor_gluino, map_smul, map_sum]
      simp only [polyAt, FreeAlgebra.lift_ι_apply, factorAt, map_smulₛₗ, map_smul, gluino_mir μ U hx, starRingEnd_apply,
        Letter.weight, phase, one_mul]
      rw [Complex.star_def, Complex.conj_ofReal, smul_comm]
      congr 1
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun β _ => smul_comm _ _ _
  | mul P Q h h' => rw [refl_mul, map_mul, map_mul, mir_mul, h, h']
  | add P Q h h' => simp only [map_add, h, h']

end LatticeMove
