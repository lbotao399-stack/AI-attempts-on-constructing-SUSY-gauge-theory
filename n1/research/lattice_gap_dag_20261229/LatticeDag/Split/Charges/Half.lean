import LatticeDag.Split.Charges.Scale

/-!
# One chirality is enough

The equations for `δ̄` on `R`, `J̄` and for `φ̄` are the adjoints of the equations for `δ`, `J` and `φ`. The adjoint exchanges the names, and
`star (δ_α V) = δ̄_α (star (par V))` is proved from the fluxes (`star_variation`).
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Action

open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels

variable {T : Theory}

/-- The sign of the reflection of one axis on a vector index. -/
def sg (μ : Fin 4) : ℂ := if μ = 0 then 1 else -1

theorem sg_sq (μ) : sg μ * sg μ = 1 := by unfold sg; split_ifs <;> norm_num
theorem sg_conj (μ) : conj (sg μ) = sg μ := by unfold sg; split_ifs <;> simp

/-- **The multiplet of one chirality.** `φ` is a scalar with `Q̄ φ = 0`, `R` is a vector, and `Q R`, the trace of `J`, and `Q̄ J`. -/
structure HalfT (T : Theory) : Prop where
  φ_scalar : ∀ g, T.rot g T.φ = T.φ
  R_vector : ∀ A B α β, T.rot (A, B) (T.bi T.R α β) = ∑ α', ∑ β', ((A⁻¹).1 α α' * (B⁻¹).1 β β') • T.bi T.R α' β'
  chiral : ∀ α, T.δb α T.φ = 0
  δR : ∀ α β β', T.δ α (T.bi T.R β β') = T.bi (fun μ => T.J μ α) β β' - (4 * T.r / 3 * eps α β) • T.lamb β'
  J_trace : ∀ α β β', T.bi (fun μ => T.J μ α) β β' - T.bi (fun μ => T.J μ β) α β' = (2 * T.r * eps α β) • T.lamb β'
  δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

/-- **The reflection of the multiplet.** `θ` is the reflection of the axis with index 0. -/
structure MirrorT (T : Theory) : Prop where
  φ : ∃ c : ℂ, c ≠ 0 ∧ T.star T.φ = c • T.φb
  R : ∀ μ, T.star (T.R μ) = sg μ • T.R μ
  J : ∀ μ α, T.star (T.J μ α) = -(sg μ • T.Jb μ α)
  Θ : ∀ μ ν, T.star (T.Θ μ ν) = (sg μ * sg ν) • T.Θ μ ν

/-! ## The adjoint and the other operations -/

theorem star_der (hf : Fields T) (inj : FieldInjective T) (μ : Fin 4) (V : T.L) : T.star (T.der μ V) = -(sg μ • T.der μ (T.star V)) := by
  refine sub_eq_zero.1 (inj _ fun h _ => ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  refine LinearMap.ext fun w => Subtype.ext ?_
  have cc : ∀ x, h x = conj (Deriv.cj h x) := fun x => by rw [Deriv.cj_apply, Complex.conj_conj]
  have d1 := hf.field_der V μ (Deriv.cj h) _ (GoT.dt_apply μ (Deriv.cj h))
  have d2 := hf.field_der (T.star V) μ h _ (GoT.dt_apply μ h)
  have e : GoT.dt μ (Deriv.cj h) = Deriv.cj (GoT.dt μ h) := Deriv.ld_cj _ h
  have cd : ∀ x, GoT.dt μ h x = conj (Deriv.cj (GoT.dt μ h) x) := fun x => by rw [Deriv.cj_apply, Complex.conj_conj]
  have key : ∀ v : T.U.smooth, ⟪(T.field (T.star (T.der μ V)) h w : T.H), (v : T.H)⟫_ℂ =
      ⟪(T.field (-(sg μ • T.der μ (T.star V))) h w : T.H), (v : T.H)⟫_ℂ := by
    intro v
    rw [← hf.field_star (T.der μ V) (Deriv.cj h) h cc v w, d1, e]
    simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, d2, Submodule.coe_neg, Submodule.coe_smul, inner_neg_left,
      inner_smul_left, inner_smul_right]
    rw [hf.field_star V _ (GoT.dt μ h) cd]
    unfold sg; split_ifs <;> simp
  have k := key (T.field (T.star (T.der μ V)) h w - T.field (-(sg μ • T.der μ (T.star V))) h w)
  rw [← sub_eq_zero, ← inner_sub_left, ← Submodule.coe_sub] at k
  exact sub_eq_zero.1 (by simpa using inner_self_eq_zero.1 k)

theorem tm_conj (μ : Fin 4) (a b : Fin 2) : conj (tm μ a b) = sg μ * tm μ b a := by
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [tm, sg, pauli]

theorem star_bi {X Y : Fin 4 → T.L} (h : ∀ μ, T.star (X μ) = sg μ • Y μ) (a b) : T.star (T.bi X a b) = T.bi Y b a := by
  simp only [Theory.bi, map_sum, LinearMap.map_smulₛₗ, h, smul_smul, tm_conj]
  exact Finset.sum_congr rfl fun μ _ => by rw [show sg μ * tm μ b a * sg μ = sg μ * sg μ * tm μ b a by ring, sg_sq, one_mul]

theorem lc_sg (μ ν ρ σ : Fin 4) : sg ρ * sg σ * lc μ ν ρ σ = -(sg μ * sg ν * lc μ ν ρ σ) := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun a b : Fin 4 => if ![μ, ν, ρ, σ] a = b then (1 : ℂ) else 0
  have e : A * Matrix.diagonal sg = Matrix.diagonal (fun a => sg (![μ, ν, ρ, σ] a)) * A := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [A, Matrix.of_apply]
    split_ifs with h <;> simp [h]
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at d
  simp only [Fin.prod_univ_four] at d
  have s : sg 0 * sg 1 * sg 2 * sg 3 = -1 := by simp [sg]
  rw [s] at d
  change _ = sg μ * sg ν * sg ρ * sg σ * A.det at d
  change sg ρ * sg σ * -A.det = -(sg μ * sg ν * -A.det)
  have r := sg_sq ρ
  have t := sg_sq σ
  linear_combination (sg ρ * sg σ) * d + sg μ * sg ν * A.det * (sg σ * sg σ) * r + sg μ * sg ν * A.det * t

section
variable (hf : Fields T) (inj : FieldInjective T) (m : MirrorT T)
include hf inj m

theorem star_divR : T.star T.divR = -T.divR := by
  simp only [Theory.divR, map_sum, star_der hf inj, m.R, map_smul, smul_smul, sg_sq, one_smul, Finset.sum_neg_distrib]

theorem star_C1 (μ ν) : T.star (T.C1 μ ν) = -((sg μ * sg ν) • T.C1 μ ν) := by
  by_cases h : μ = ν
  · subst h
    simp only [Theory.C1, if_true, map_sub, star_divR hf inj m, star_der hf inj, m.R, map_smul, smul_smul, sg_sq, one_smul]
    abel
  · simp only [Theory.C1, h, if_false, sub_zero, star_der hf inj, m.R, map_smul, smul_smul, mul_comm (sg ν)]

theorem star_C3 (μ ν) : T.star (T.C3 μ ν) = (sg μ * sg ν) • T.C3 μ ν := by
  simp only [Theory.C3, map_sum, LinearMap.map_smulₛₗ, star_der hf inj, m.R, map_smul, smul_neg, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
  have c : conj (lc μ ν ρ σ) = lc μ ν ρ σ := by
    rw [lc, map_neg, RingHom.map_det]
    refine congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => -M.det) (Matrix.ext fun a b => ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [c, ← neg_smul]
  congr 1
  linear_combination -(lc_sg μ ν ρ σ)

/-- **The mirror half of the variations**, with the number `r̄` that belongs to it. -/
theorem variations_of_half (h : HalfT T) (ss : ∀ V, T.star (T.star V) = V) (par_R : ∀ μ, T.par (T.R μ) = T.R μ) (par_φ : T.par T.φb = T.φb)
    (par_J : ∀ μ α, T.par (T.J μ α) = -T.J μ α) (par_star : ∀ V, T.par (T.star V) = T.star (T.par V))
    (sv : ∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V))) : ∃ rb, CurrentVariationsT (withNumbers T T.a T.r rb) := by
  obtain ⟨c, c0, hc⟩ := m.φ
  have pp : ∀ V, T.par (T.par V) = V := Xi.par_par
  have svb (α V) : T.star (T.δb α V) = T.δ α (T.star (T.par V)) := by
    have := congrArg T.star (sv α (T.star (T.par V)))
    rw [ss, par_star, ss, pp, ← par_star] at this
    rw [← this, par_star]
  have c' : T.star T.φb = (conj c)⁻¹ • T.φ := by
    have := congrArg T.star hc
    rw [ss, LinearMap.map_smulₛₗ] at this
    rw [this, smul_smul, inv_mul_cancel₀ (by simpa using c0), one_smul]
  have sl (β) : T.star (T.lamb β) = (conj c)⁻¹ • T.lam β := by rw [Theory.lamb, svb, par_φ, c', map_smul, Theory.lam]
  have sR (a b) : T.star (T.bi T.R a b) = T.bi T.R b a := star_bi m.R a b
  have sJ (α a b) : T.star (T.bi (fun μ => T.J μ α) a b) = -T.bi (fun μ => T.Jb μ α) b a := by
    rw [star_bi (Y := fun μ => -T.Jb μ α) (fun μ => by rw [m.J, smul_neg])]
    simp [Theory.bi, Finset.sum_neg_distrib]
  have pR (a b) : T.par (T.bi T.R a b) = T.bi T.R a b := by simp only [Theory.bi, map_sum, map_smul, par_R]
  have ce (a b) : conj (eps a b) = eps a b := by unfold eps; split_ifs <;> simp
  refine ⟨conj T.r * (conj c)⁻¹, ?_⟩
  refine ⟨h.δR, fun α β β' => ?_, h.J_trace, fun α β β' => ?_, h.δbJ, fun α μ α' => ?_⟩
  · have e := congrArg T.star (h.δR α β' β)
    rw [sv, pR, sR, map_sub, sJ, LinearMap.map_smulₛₗ, sl, smul_smul] at e
    refine e.trans ?_
    simp only [map_mul, map_div₀, Complex.conj_ofNat, ce, epsd]
    change _ = -T.bi (fun μ => T.Jb μ α) β β' + (4 * (conj T.r * (conj c)⁻¹) / 3 * -eps α β') • T.lam β
    module
  · have e := congrArg T.star (h.J_trace α β' β)
    rw [map_sub, sJ, sJ, LinearMap.map_smulₛₗ, sl, smul_smul] at e
    simp only [map_mul, Complex.conj_ofNat, ce] at e
    change T.bi (fun μ => T.Jb μ α) β β' - T.bi (fun μ => T.Jb μ β') β α = (2 * (conj T.r * (conj c)⁻¹) * epsd α β') • T.lam β
    rw [← neg_inj, epsd, neg_sub, ← sub_eq_zero]
    rw [← sub_eq_zero] at e
    rw [← e]
    module
  · have e := congrArg T.star (h.δbJ α μ α')
    rw [svb, par_J, map_neg, m.J, neg_neg, map_smul] at e
    have e := congrArg (fun V => sg μ • V) e
    simp only [smul_smul, sg_sq, one_smul] at e
    change T.δ α (T.Jb μ α') = (T.a : ℂ) • ∑ ν, tm ν α α' • (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)
    rw [e, LinearMap.map_smulₛₗ, Complex.conj_ofReal, smul_comm]
    congr 1
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [LinearMap.map_smulₛₗ, map_add, map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, m.Θ, star_C1 hf inj m, star_C3 hf inj m, tm_conj]
    simp only [map_div₀, map_one, Complex.conj_ofNat]
    have q : sg μ * (sg ν * tm ν α α' * (sg μ * sg ν)) = tm ν α α' := by
      linear_combination tm ν α α' * (sg ν * sg ν) * sg_sq μ + tm ν α α' * sg_sq ν
    simp only [smul_add, smul_sub, smul_neg, smul_smul]
    rw [show sg μ * (sg ν * tm ν α α' * (1 / 2 * (sg μ * sg ν))) = tm ν α α' * (1 / 2) by linear_combination (1 / 2 : ℂ) * q,
      show sg μ * (sg ν * tm ν α α' * (1 / 4 * (sg μ * sg ν))) = tm ν α α' * (1 / 4) by linear_combination (1 / 4 : ℂ) * q, q, sub_eq_add_neg]

omit hf inj in
theorem reflection_of_mirror (ss : ∀ V, T.star (T.star V) = V) : ReflectionT T := by
  obtain ⟨c, -, hc⟩ := m.φ
  refine ⟨⟨c, hc⟩, ⟨-1, fun α β γ => ?_⟩, fun μ ν => ?_⟩
  · have j (μ α) : T.star (T.Jb μ α) = sg μ • -T.J μ α := by
      have := congrArg T.star (m.J μ α)
      rw [ss, map_neg, LinearMap.map_smulₛₗ, sg_conj] at this
      rw [this, neg_neg, smul_smul, sg_sq, one_smul]
    rw [map_add, star_bi (Y := fun μ => -T.J μ γ) (fun μ => j μ γ), star_bi (Y := fun μ => -T.J μ α) (fun μ => j μ α)]
    simp only [Theory.bi, smul_neg, Finset.sum_neg_distrib]
    module
  · rw [m.Θ]
    congr 1
    unfold sg
    by_cases a : μ = 0 <;> by_cases b : ν = 0 <;> simp [a, b]

end

/-! ## The leaves -/

variable {P : Programme} {E : Euclid P}

/-- **Leaf, core.** The current multiplet of one chirality, for some numbers `a, r`.
Source: OA `overlap_supercharge_algebra_dec25.md` Theorem 2 (17), (18) and Theorem 4 (32)–(36); for the rotations of `φ` and `R` Lemma 2 (13) and Theorem 5 (38).
The note has a sign `ς = ±1` before the term with `C3`, which depends on the orientation in `γ₅`. Here it is `+1`. Upstream tested with random numbers that
this is the sign that fits our `tm` and `lc` (#1686, comment 8217323839). -/
def HalfMultiplet (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → ∃ (a : ℝ) (r : ℂ), HalfT (withNumbers (P.limit s).T a r 0)

/-- **Condition on the names.** The reflection of an axis exchanges `φ` with `φ̄` and `J` with `J̄`, and `R`, `Θ` are real.
Source: OA `overlap_schedule_symmetry_dec26.md` §8: "$\bar J$ is the reflection of $J$". -/
def MirrorNames (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → MirrorT (P.limit s).T

theorem currentStar_of_mirror (m : MirrorNames P) : CurrentStar P := fun s e α => by simp [(m s e).J 0 α, sg]

/-- **The leaves `ChiralLabels`, `CurrentVariations` and `Reflection`** from one chirality and the reflection of the names. -/
theorem multiplet_of_half (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E)
    (odd : Energy.OddCurrents P) (cons : CurrentConserved P) (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime)
    {n : Names} (named : Named P n) (dims : NameDims n) (half : HalfMultiplet P) (mirror : MirrorNames P) (supplied : Supplied P) :
    ChiralLabels P ∧ CurrentVariations P ∧ Reflection P := by
  have key (s) (e : EnergyZero (P.limit s).T) : ChiralLabelsT (P.limit s).T ∧ CurrentVariationsT (P.limit s).T ∧ ReflectionT (P.limit s).T := by
    have B := built l c chosen s
    have inj := mixtureInjective_of_leaves l c chosen s
    have m := mirror s e
    have sv := starVariation l c chosen words odd cons ward real (currentStar_of_mirror mirror) s e
    obtain ⟨a, r, h⟩ := half s e
    have sp := star_par_of_built (l.rot s) B
    have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
      obtain ⟨V, rfl⟩ := B.onto V
      rw [B.star, B.star]; exact (null_iff B _ _).1 ((l.refl s).star_star V)
    have ps (V) : (P.limit s).T.par ((P.limit s).T.star V) = (P.limit s).T.star ((P.limit s).T.par V) := by
      rw [← sp V, Xi.par_par]
    have pR (μ) : (P.limit s).T.par ((P.limit s).T.R μ) = (P.limit s).T.R μ := by
      refine WardLabels.comp_eq (X := fun μ => (P.limit s).T.par ((P.limit s).T.R μ)) (Y := (P.limit s).T.R) (fun b b' => ?_) μ
      have e := h.R_vector (-1) (-1) b b'
      rw [GoT.inv_neg_one] at e
      change (P.limit s).T.rot (-1, -1) ((P.limit s).T.bi (P.limit s).T.R b b') = ∑ α', ∑ β', _ • (P.limit s).T.bi (P.limit s).T.R α' β' at e
      have e' : (P.limit s).T.bi (fun μ => (P.limit s).T.par ((P.limit s).T.R μ)) b b' = (P.limit s).T.rot (-1, -1) ((P.limit s).T.bi (P.limit s).T.R b b') := by
        simp only [Theory.bi, map_sum, map_smul, Theory.par]
      refine e'.trans (e.trans ?_)
      fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two] <;> rfl
    have pφ : (P.limit s).T.par (P.limit s).T.φ = (P.limit s).T.φ := h.φ_scalar _
    obtain ⟨k, k0, hk⟩ := m.φ
    have φb : (P.limit s).T.φb = k⁻¹ • (P.limit s).T.star (P.limit s).T.φ := by rw [hk, smul_smul, inv_mul_cancel₀ k0, one_smul]
    have pφb : (P.limit s).T.par (P.limit s).T.φb = (P.limit s).T.φb := by rw [φb, map_smul, ps, pφ]
    have d := dims_of_names B (named s) dims
    obtain ⟨rb, v⟩ := variations_of_half (T := withNumbers (P.limit s).T a r 0) { B.fields with } inj ⟨m.φ, m.R, m.J, m.Θ⟩ h ss pR pφb
      (fun μ α => ((odd s).1 μ α).1) ps sv
    refine ⟨⟨d.1, d.2.1, fun g => ⟨h.φ_scalar g, ?_⟩, h.R_vector, fun α => ⟨h.chiral α, ?_⟩⟩, supplied.numbers s ⟨a, r, rb, v⟩,
      reflection_of_mirror m ss⟩
    · obtain ⟨A, C⟩ := g
      have cj (X : SL2) : ∃ Y : SL2, Y.1 = X.1.map conj := ⟨⟨X.1.map conj, by
        have := RingHom.map_det (starRingEnd ℂ) X.1
        rw [X.2, map_one] at this; exact this.symm⟩, rfl⟩
      obtain ⟨A', hA⟩ := cj A
      obtain ⟨C', hC⟩ := cj C
      have r (V) : (P.limit s).T.star ((P.limit s).T.rot (C', A') V) = (P.limit s).T.rot (A, C) ((P.limit s).T.star V) := by
        obtain ⟨V, rfl⟩ := B.onto V
        rw [B.rot, B.star, B.star, B.rot]
        exact (null_iff B _ _).1 ((l.rot s).star_rot C' A' A C (by rw [hA]; ext; simp) (by rw [hC]; ext; simp) V)
      rw [φb, map_smul, ← r, show (P.limit s).T.rot (C', A') (P.limit s).T.φ = _ from h.φ_scalar _]; rfl
    · have := sv α
      have z : (P.limit s).T.δ α ((P.limit s).T.star (P.limit s).T.φ) = 0 := by
        have q := sv α ((P.limit s).T.star (P.limit s).T.φ)
        rw [ps, ss, pφ, show (P.limit s).T.δb α (P.limit s).T.φ = 0 from h.chiral α] at q
        rw [← ss ((P.limit s).T.δ α _), q, map_zero]
      rw [φb, map_smul, z, smul_zero]
  exact ⟨fun s e => (key s e).1, fun s e => (key s e).2.1, fun s e => (key s e).2.2⟩

end LatticeDag.Action
