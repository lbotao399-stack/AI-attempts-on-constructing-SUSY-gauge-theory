import LatticeDag.Split.Charges.WardMultiplet

/-!
# The supersymmetry algebra on labels, from the flux identities

`labelAlgebra`: the anticommutators on all labels follow from the flux identities of `J`, `J̄`, `Θ`, the equations of the current
multiplet, the chirality of `φ, φ̄`, and `Q Q R = 0 = Q̄ Q̄ R` (only on `R`). No leaf here.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.WardLabels

open LatticeDag.Xi

variable {T : Theory}

/-- Two equal charges anticommute on the axial current. -/
structure RSquareT (T : Theory) : Prop where
  Q : ∀ α β b b', T.δ α (T.δ β (T.bi T.R b b')) + T.δ β (T.δ α (T.bi T.R b b')) = 0
  Qb : ∀ α β b b', T.δb α (T.δb β (T.bi T.R b b')) + T.δb β (T.δb α (T.bi T.R b b')) = 0

theorem homog {A B : Module.End ℂ T.L}
    (h : ∀ (V : T.L) (e : ℂ), T.par V = e • V → (e = 1 ∨ e = -1) → A V = B V) (V) : A V = B V := by
  have p := Xi.par_par V
  have a := h (V + T.par V) 1 (by rw [map_add, p, one_smul, add_comm]) (Or.inl rfl)
  have b := h (V - T.par V) (-1) (by rw [map_sub, p, neg_one_smul, neg_sub]) (Or.inr rfl)
  rw [map_add, map_add] at a
  rw [map_sub, map_sub] at b
  have : (2 : ℂ) • A V = (2 : ℂ) • B V := by
    rw [two_smul, two_smul]
    calc A V + A V = (A V + A (T.par V)) + (A V - A (T.par V)) := by abel
      _ = B V + B V := by rw [a, b]; abel
  exact smul_right_injective _ two_ne_zero this

set_option maxHeartbeats 4000000 in
theorem lc_swap : ∀ μ ν ρ σ, lc ρ ν μ σ = -lc μ ν ρ σ := by
  intro μ ν ρ σ
  have : (Matrix.of fun a b : Fin 4 => if ![ρ, ν, μ, σ] a = b then (1 : ℂ) else 0) =
      (Matrix.of fun a b : Fin 4 => if ![μ, ν, ρ, σ] a = b then (1 : ℂ) else 0).submatrix (Equiv.swap 0 2) id := by
    ext a b
    fin_cases a <;> rfl
  rw [lc, this, Matrix.det_permute, Equiv.Perm.sign_swap (by decide), lc]
  simp

section
variable {ω : Word T.L → ℂ} (L : Local T ω)
include L

theorem flux_C1 (ν : Fin 4) {F : Test} {l : Word T.L} (s : ∀ μ, SepA (partialT μ F :: tests l)) :
    ∑ μ, ω ((T.C1 μ ν, partialT μ F) :: l) = 0 :=
  improvement L (fun ρ μ => (if ρ = ν then T.R μ else 0) - if μ = ν then T.R ρ else 0) (fun ρ μ => by simp)
    (fun μ => by
      have h1 : ∑ ρ, T.der ρ (if ρ = ν then T.R μ else 0) = T.der ν (T.R μ) := by
        rw [Finset.sum_eq_single ν (fun b _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp only [map_sub, Finset.sum_sub_distrib, h1, Theory.C1, Theory.divR]
      split_ifs <;> simp) s

theorem flux_C3 (ν : Fin 4) {F : Test} {l : Word T.L} (s : ∀ μ, SepA (partialT μ F :: tests l)) :
    ∑ μ, ω ((T.C3 μ ν, partialT μ F) :: l) = 0 :=
  improvement L (fun ρ μ => ∑ σ, lc μ ν ρ σ • T.R σ) (fun ρ μ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ _ => by rw [lc_swap ρ ν μ σ, neg_smul])
    (fun μ => by simp only [Theory.C3, map_sum, map_smul]) s

/-- The flux of `Q̄ J`, a multiple of `Θ` with improvements. -/
theorem flux_stress (sw : ∀ ν, Ward T ω (fun μ => T.Θ μ ν) (T.der ν)) {X : Fin 4 → T.L} {α α' : Fin 2} (c c' : ℂ)
    (hX : ∀ μ, X μ = (T.a : ℂ) • ∑ ν, tm ν α α' • (T.Θ μ ν + c • T.C1 μ ν + c' • T.C3 μ ν)) {V : T.L} {g F : Test} {l : Word T.L}
    (s : SepA (g :: tests l)) (k : Cut g F) (d : ∀ f ∈ tests l, Disjoint (tsupport F) (tsupport f)) :
    ∑ μ, ω ((X μ, partialT μ F) :: (V, g) :: l) = ω (((T.a : ℂ) • T.dd α α' V, g) :: l) := by
  have q (μ) : SepA (partialT μ F :: tests ((V, g) :: l)) := sep_flux s k d μ
  have e (μ) : ω ((X μ, partialT μ F) :: (V, g) :: l) = T.a * ∑ ν, tm ν α α' * (ω ((T.Θ μ ν, partialT μ F) :: (V, g) :: l) +
      c * ω ((T.C1 μ ν, partialT μ F) :: (V, g) :: l) + c' * ω ((T.C3 μ ν, partialT μ F) :: (V, g) :: l)) := by
    rw [hX, w_smul L _ (q μ), w_sum L _ _ (q μ)]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [w_smul L _ (q μ), w_add L (q μ), w_add L (q μ), w_smul L _ (q μ), w_smul L _ (q μ)]
  have r : ω (((T.a : ℂ) • T.dd α α' V, g) :: l) = T.a * ∑ ν, tm ν α α' * ω ((T.der ν V, g) :: l) := by
    rw [w_smul L _ s, Theory.dd, LinearMap.sum_apply, w_sum L _ _ s]
    congr 1
    exact Finset.sum_congr rfl fun ν _ => by rw [LinearMap.smul_apply, w_smul L _ s]
  simp only [e, ← Finset.mul_sum]
  rw [r, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, flux_C1 L ν q,
    flux_C3 L ν q, sw ν V g F l s k.1 k.2 d]
  ring

theorem mixed (w : ∀ α, Ward T ω (fun μ => T.J μ α) (T.δ α) ∧ Ward T ω (fun μ => T.Jb μ α) (T.δb α))
    (sw : ∀ ν, Ward T ω (fun μ => T.Θ μ ν) (T.der ν)) (cs : CurrentSpinT T) (sp : Charges.ChargeSpinT T)
    (δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
      (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)) (α α' V) :
    T.δ α (T.δb α' V) + T.δb α' (T.δ α V) = (T.a : ℂ) • T.dd α α' V := by
  refine homog (T := T) (A := T.δ α * T.δb α' + T.δb α' * T.δ α) (B := (T.a : ℂ) • T.dd α α') (fun V e hV he => ?_) V
  change T.δ α (T.δb α' V) + T.δb α' (T.δ α V) = (T.a : ℂ) • T.dd α α' V
  refine ext L fun g l s => ?_
  replace s : SepA (g :: tests l) := s
  obtain ⟨F, c, d⟩ := cut_away s
  rw [add_comm, ← nested L (w α).1 (w α').2 (fun μ => cs.par.1 μ α) (fun μ => cs.par.2 μ α') (Charges.par_δ sp α)
    (Charges.par_δb sp α') hV he s c d]
  exact flux_stress L sw _ _ (fun μ => δbJ α' μ α) s c d

/-- If all `Q_β J_α` have no flux, then `Q_α` and `Q_β` anticommute. -/
theorem anti_of_flux {J K : Fin 4 → T.L} {δ η : Module.End ℂ T.L} (wJ : Ward T ω J δ) (wK : Ward T ω K η)
    (pJ : ∀ μ, T.par (J μ) = -J μ) (pK : ∀ μ, T.par (K μ) = -K μ)
    (pδ : ∀ V, T.par (δ V) = -δ (T.par V)) (pη : ∀ V, T.par (η V) = -η (T.par V))
    (A : Fin 4 → Fin 4 → T.L) (as : ∀ ρ μ, A ρ μ = -A μ ρ) (hX : ∀ μ, η (J μ) = ∑ ρ, T.der ρ (A ρ μ)) (V) :
    η (δ V) + δ (η V) = 0 := by
  refine homog (T := T) (A := η * δ + δ * η) (B := 0) (fun V e hV he => ?_) V
  refine ext L fun g l s => ?_
  replace s : SepA (g :: tests l) := s
  obtain ⟨F, c, d⟩ := cut_away s
  change ω ((η (δ V) + δ (η V), g) :: l) = ω ((0, g) :: l)
  rw [w_zero L s, ← nested L wJ wK pJ pK pδ pη hV he s c d]
  exact improvement L A as hX fun μ => sep_flux s c d μ

/-- **The algebra on labels.** -/
theorem labelAlgebra (w : ∀ α, Ward T ω (fun μ => T.J μ α) (T.δ α) ∧ Ward T ω (fun μ => T.Jb μ α) (T.δb α))
    (sw : ∀ ν, Ward T ω (fun μ => T.Θ μ ν) (T.der ν)) (cs : CurrentSpinT T) (sp : Charges.ChargeSpinT T)
    (cv : Charges.CurrentVariationsT T) (ch : ∀ α, T.δb α T.φ = 0 ∧ T.δ α T.φb = 0) (sq : RSquareT T) :
    Charges.LabelAlgebraT T := by
  have mx := mixed L w sw cs sp cv.δbJ
  have lb (β b') : T.δ β (T.lamb b') = (T.a : ℂ) • T.dd β b' T.φb := by
    rw [← mx β b' T.φb, (ch β).2, map_zero, add_zero]; rfl
  have lb' (β b) : T.δb β (T.lam b) = (T.a : ℂ) • T.dd b β T.φ := by
    rw [← mx b β T.φ, (ch β).1, map_zero, zero_add]; rfl
  refine ⟨fun α β V => ?_, fun α β V => ?_, mx, der_der L, fun α μ V => var_der L (w α).2 μ V⟩
  · -- `Q_α J_β`
    have form (b b') : T.δ α (T.bi (fun μ => T.J μ β) b b') = (2 * T.r / 3) •
        (eps β b • (T.a : ℂ) • T.dd α b' T.φb + eps α b • (T.a : ℂ) • T.dd β b' T.φb) := by
      refine solve (D := fun α β b => T.δ α (T.bi (fun μ => T.J μ β) b b')) (S := fun α β b => T.δ α (T.δ β (T.bi T.R b b')))
        (u := fun α => (T.a : ℂ) • T.dd α b' T.φb) (r := T.r) (fun α β b => ?_) (fun α β b => sq.Q α β b b') (fun α β b => ?_) α β b
      · beta_reduce; rw [cv.δR, map_sub, map_smul, lb, sub_add_cancel]
      · beta_reduce; rw [← map_sub, cv.J_trace, map_smul, lb]
    refine anti_of_flux L (J := fun μ => T.J μ β) (K := fun μ => T.J μ α) (w β).1 (w α).1 (fun μ => cs.par.1 μ β)
      (fun μ => cs.par.1 μ α) (Charges.par_δ sp β) (Charges.par_δ sp α)
      (fun ρ μ => (2 * T.r / 3 * T.a * sd β α ρ μ) • T.φb) (fun ρ μ => by beta_reduce; rw [sd_anti β α ρ μ]; module) (fun μ => ?_) V
    refine comp_eq (X := fun μ => T.δ α (T.J μ β)) (Y := fun μ => ∑ ρ, T.der ρ ((2 * T.r / 3 * T.a * sd β α ρ μ) • T.φb)) (fun b b' => ?_) μ
    have l1 : ∑ μ, tm μ b b' • T.δ α (T.J μ β) = T.δ α (T.bi (fun μ => T.J μ β) b b') := by simp only [Theory.bi, map_sum, map_smul]
    have l2 : ∑ μ, tm μ b b' • ∑ ρ, T.der ρ ((2 * T.r / 3 * T.a * sd β α ρ μ) • T.φb) =
        ∑ ρ, (2 * T.r / 3 * T.a * ∑ μ, tm μ b b' * sd β α ρ μ) • T.der ρ T.φb := by
      simp only [Finset.smul_sum, map_smul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun μ _ => by ring
    rw [l1, l2, form]
    simp only [sd_comp]
    simp only [Theory.dd, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smul_apply]
    module
  · have form (b b') : T.δb α (T.bi (fun μ => T.Jb μ β) b b') = (2 * T.rb / 3) •
        (epsd β b' • (T.a : ℂ) • T.dd b α T.φ + epsd α b' • (T.a : ℂ) • T.dd b β T.φ) := by
      have := solve (D := fun α β b' => T.δb α (T.bi (fun μ => T.Jb μ β) b b')) (S := fun α β b' => -T.δb α (T.δb β (T.bi T.R b b')))
        (u := fun α => (T.a : ℂ) • T.dd b α T.φ) (r := -T.rb) (fun α β b' => ?_)
        (fun α β b' => by beta_reduce; rw [← neg_add, sq.Qb α β b b', neg_zero]) (fun α β b' => ?_) α β b'
      · beta_reduce at this
        rw [this]; simp only [epsd]; module
      · beta_reduce; rw [cv.δbR, map_add, map_neg, map_smul, lb']; simp only [epsd]; module
      · beta_reduce; rw [← map_sub, cv.Jb_trace, map_smul, lb']; simp only [epsd]; module
    refine anti_of_flux L (J := fun μ => T.Jb μ β) (K := fun μ => T.Jb μ α) (w β).2 (w α).2 (fun μ => cs.par.2 μ β)
      (fun μ => cs.par.2 μ α) (Charges.par_δb sp β) (Charges.par_δb sp α)
      (fun ρ μ => (2 * T.rb / 3 * T.a * sdb β α ρ μ) • T.φ) (fun ρ μ => by beta_reduce; rw [sdb_anti β α ρ μ]; module) (fun μ => ?_) V
    refine comp_eq (X := fun μ => T.δb α (T.Jb μ β)) (Y := fun μ => ∑ ρ, T.der ρ ((2 * T.rb / 3 * T.a * sdb β α ρ μ) • T.φ)) (fun b b' => ?_) μ
    have l1 : ∑ μ, tm μ b b' • T.δb α (T.Jb μ β) = T.δb α (T.bi (fun μ => T.Jb μ β) b b') := by simp only [Theory.bi, map_sum, map_smul]
    have l2 : ∑ μ, tm μ b b' • ∑ ρ, T.der ρ ((2 * T.rb / 3 * T.a * sdb β α ρ μ) • T.φ) =
        ∑ ρ, (2 * T.rb / 3 * T.a * ∑ μ, tm μ b b' * sdb β α ρ μ) • T.der ρ T.φ := by
      simp only [Finset.smul_sum, map_smul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun μ _ => by ring
    rw [l1, l2, form]
    simp only [sdb_comp]
    simp only [Theory.dd, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smul_apply]
    module

end

end LatticeDag.WardLabels
