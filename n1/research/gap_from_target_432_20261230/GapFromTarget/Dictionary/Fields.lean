import GoT.Lib.Band
import GoT.Lib.Lorentz
import GapFromTarget.Dictionary.Data

/-!
# Fields, labels and variations in the frame of the gap theorem
-/

noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}
  (S : Sector o d δ δstar F) (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V)

/-- Scaling a fixed cutoff outwards gives a uniform bound for each seminorm. -/
private theorem cutoff_bound (f χ : GoT.Test) (k n : ℕ) :
    ∃ C : ℝ, ∀ (r : ℝ), 1 ≤ r → ∀ g : GoT.Test, (∀ x, g x = χ (r⁻¹ • x) * f x) →
      SchwartzMap.seminorm ℂ k n (g - f) ≤ C := by
  let B := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    SchwartzMap.seminorm ℂ 0 i χ * SchwartzMap.seminorm ℂ k (n-i) f
  refine ⟨B + SchwartzMap.seminorm ℂ k n f, fun r hr g hg => ?_⟩
  refine (map_sub_le_add _ _ _).trans (add_le_add_left ?_ _)
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by unfold B; positivity) fun x => ?_
  have e : ⇑g = fun y => χ (r⁻¹ • y) * f y := funext hg
  rw [e]
  have hc : ContDiff ℝ n (fun y => χ (r⁻¹ • y)) := (χ.smooth n).comp (contDiff_const_smul _)
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hc (f.smooth n) x le_rfl)
    (by positivity : 0 ≤ ‖x‖ ^ k)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : ‖iteratedFDeriv ℝ i (fun y => χ (r⁻¹ • y)) x‖ ≤ SchwartzMap.seminorm ℂ 0 i χ := by
    rw [congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := i) r⁻¹ (χ.smooth i)) x,
      norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r⁻¹)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr))).trans ?_
    simpa using SchwartzMap.le_seminorm ℂ 0 i χ (r⁻¹ • x)
  rw [← mul_assoc, mul_comm (‖x‖ ^ k), mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity))
    (SchwartzMap.le_seminorm ℂ k (n-i) f x) (by positivity) (by positivity)

/-- Cut off a test on expanding balls. Outside the ball use one extra power of decay. -/
private theorem approx_compact (f : GoT.Test) :
    ∃ g : ℕ → GoT.Test, (∀ m, HasCompactSupport (g m)) ∧ Tendsto g atTop (𝓝 f) := by
  obtain ⟨χ, hc, -, h1, -⟩ := Band.exists_cutoff (isCompact_closedBall (0 : E4) 1)
    isOpen_univ (Set.subset_univ _)
  have ex (m : ℕ) : ∃ g : GoT.Test, HasCompactSupport g ∧
      ∀ x, g x = χ (((m : ℝ) + 1)⁻¹ • x) * f x := by
    let r := ((m : ℝ) + 1)⁻¹
    let A : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.smulLeft (Units.mk0 r (by unfold r; positivity))
    have cs : HasCompactSupport (fun x => χ (A x) * f x) := (hc.comp_homeomorph A.toHomeomorph).mul_right
    have sm : ContDiff ℝ ∞ (fun x => χ (A x) * f x) := ((χ.smooth ⊤).comp A.contDiff).mul (f.smooth ⊤)
    exact ⟨cs.toSchwartzMap sm, cs, fun _ => rfl⟩
  choose g cg hg using ex
  refine ⟨g, cg, ((schwartz_withSeminorms ℂ E4 ℂ).tendsto_nhds_atTop g f).mpr ?_⟩
  rintro ⟨k,n⟩ ε hε
  obtain ⟨C, hC⟩ := cutoff_bound f χ (k+1) n
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (ε/2))
  refine ⟨M, fun m hm => ?_⟩
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n (g m - f)
    (by positivity : 0 ≤ ε/2) fun x => ?_) (by linarith)
  by_cases hx : ‖x‖ < (m : ℝ) + 1
  · have eq : ⇑(g m - f) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      have hy' : ((m : ℝ) + 1)⁻¹ • y ∈ Metric.closedBall (0 : E4) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          inv_mul_le_iff₀ (by positivity), mul_one]
        exact le_of_lt hy
      change g m y - f y = 0
      rw [hg, h1.self_of_nhdsSet _ hy', one_mul, sub_self]
    rw [(eq.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, norm_zero, mul_zero]
    positivity
  · have h : C / (ε / 2) < ‖x‖ := hM.trans_le ((Nat.cast_le.mpr hm).trans
        (le_trans (le_add_of_nonneg_right zero_le_one) (le_of_not_gt hx)))
    have h' := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp h
    have hpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity : 0 < (m : ℝ)+1) (le_of_not_gt hx)
    have b := (SchwartzMap.le_seminorm ℂ (k+1) n (g m - f) x).trans
      (hC (m+1) (by simp) (g m) (hg m))
    rw [pow_succ', mul_assoc] at b
    exact le_of_mul_le_mul_left (b.trans h'.le) hpos

theorem field_injective : FieldInjective (S.theory j N) := by
  intro v hv
  obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
  apply (Submodule.Quotient.mk_eq_zero S.null).mpr
  intro f
  refine LinearMap.ext fun ψ => ?_
  let h : GoT.Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pt.toContinuousLinearEquiv f
  have eh : pull h = f := by
    ext x
    change f (pt (pt.symm x)) = f x
    rw [pt.apply_symm_apply]
  obtain ⟨g, cg, hg⟩ := approx_compact h
  have t := ((S.wightman.tempered v (F.field v f ψ) ψ).comp pull.continuous).continuousAt.tendsto
    (x := h) |>.comp hg
  have z (m : ℕ) : F.field v (pull (g m)) ψ = 0 := by
    apply S.e.injective
    rw [map_zero]
    exact (S.field_apply j N v (g m) ψ).symm.trans (LinearMap.congr_fun (hv (g m) (cg m)) (S.e ψ))
  change Tendsto (fun m => ⟪(F.field v f ψ : F.H), (F.field v (pull (g m)) ψ : F.H)⟫_ℂ)
    atTop (𝓝 ⟪(F.field v f ψ : F.H), (F.field v (pull h) ψ : F.H)⟫_ℂ) at t
  simp only [eh, z, Submodule.coe_zero, inner_zero_right] at t
  exact Subtype.ext (inner_self_eq_zero.mp (tendsto_nhds_unique t tendsto_const_nhds))

theorem field_star (v : (S.theory j N).L) (h h' : GoT.Test) (hh : ∀ x, h' x = conj (h x)) (ψ χ : (S.theory j N).U.smooth) :
    ⟪(χ : (S.theory j N).H), ((S.theory j N).field v h ψ : (S.theory j N).H)⟫_ℂ =
      ⟪((S.theory j N).field ((S.theory j N).star v) h' χ : (S.theory j N).H), (ψ : (S.theory j N).H)⟫_ℂ := by
  obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
  obtain ⟨ψ, rfl⟩ := S.e.surjective ψ
  obtain ⟨χ, rfl⟩ := S.e.surjective χ
  have a := S.wightman.adjoint v (pull h) (pull h') ψ χ (fun x => hh (pt.symm x))
  apply_fun conj at a
  simp only [inner_conj_symm] at a
  change ⟪(S.e χ : F.H), (S.move (F.field v (pull h)) (S.e ψ) : F.H)⟫_ℂ =
    ⟪(S.move (F.field (o.star v) (pull h')) (S.e χ) : F.H), (S.e ψ : F.H)⟫_ℂ
  rw [move_apply, move_apply]
  exact a

private theorem pull_deriv (μ : Fin 4) (h h' : GoT.Test)
    (hh : ∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) (x : Space) :
    (if μ = 0 then pull h' else -pull h') x =
      fderiv ℝ (pull h) x (EuclideanSpace.single (index μ) 1) := by
  have a := (h.differentiableAt.hasFDerivAt.comp x pt.symm.hasFDerivAt).fderiv
  have b : pt.symm (EuclideanSpace.single (index μ) 1) =
      if μ = 0 then EuclideanSpace.single μ 1 else -EuclideanSpace.single μ 1 := by
    apply pt.injective
    rw [pt.apply_symm_apply]
    ext i
    fin_cases μ <;> fin_cases i <;> simp [pt_apply, point, index]
  change _ = fderiv ℝ (⇑h ∘ pt.symm) x _
  rw [a]
  change _ = fderiv ℝ h (pt.symm x) (pt.symm (EuclideanSpace.single (index μ) 1))
  rw [b]
  split <;> simp [pull, hh]

theorem field_der (v : (S.theory j N).L) (μ : Fin 4) (h h' : GoT.Test) (hh : ∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) :
    (S.theory j N).field ((S.theory j N).der μ v) h = (if μ = 0 then -I else -1) • (S.theory j N).field v h' := by
  obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
  change S.act (-S.null.mkQ (d (index μ) v)) h = (if μ = 0 then -I else (-1 : ℂ)) • S.act (S.null.mkQ v) h'
  rw [map_neg, LinearMap.neg_apply]
  refine LinearMap.ext fun ψ => ?_
  obtain ⟨ψ, rfl⟩ := S.e.surjective ψ
  change -(S.move (F.field (d (index μ) v) (pull h)) (S.e ψ)) =
    (if μ = 0 then -I else (-1 : ℂ)) • S.move (F.field v (pull h')) (S.e ψ)
  rw [move_apply, move_apply, S.derivative _ _ _ _ (pull_deriv μ h h' hh)]
  have a : F.field v (-pull h') ψ = -F.field v (pull h') ψ := by
    change S.smeared v (-pull h') ψ = -S.smeared v (pull h') ψ
    rw [map_neg, LinearMap.neg_apply]
  fin_cases μ <;> simp [index, a]

theorem field_trans (v : (S.theory j N).L) (y : E4) (h h' : GoT.Test) (hh : ∀ x, h' (x + y) = h x) (ψ : (S.theory j N).U.smooth) :
    (S.theory j N).U.trans y ((S.theory j N).field v h ψ) =
      ((S.theory j N).field v h' ⟨(S.theory j N).U.trans y ψ, PoincareRep.trans_mem ψ.2 y⟩ : (S.theory j N).H) := by
  obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
  obtain ⟨ψ, rfl⟩ := S.e.surjective ψ
  let χ : F.domain := ⟨F.poincare (point y) 1 ψ, S.wightman.poincare_domain _ _ _ ψ.2⟩
  change F.poincare (point y) 1 (S.move (F.field v (pull h)) (S.e ψ)) =
    (S.move (F.field v (pull h')) (S.e χ) : F.H)
  rw [move_apply, move_apply]
  have a : TargetReconstruction.IsConj 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have b := S.wightman.covariant (point y) 1 1 v (pull h) (pull h') ψ χ a (by
    intro x
    obtain ⟨z, rfl⟩ := pt.surjective x
    rw [pt_apply, ← point_lorentz, Lorentz.lorentz_one]
    change pull h' (pt y + pt z) = _
    rw [← map_add, pt_apply, pull_apply, pull_apply, add_comm, hh]) rfl
  change F.poincare (point y) 1 (F.field v (pull h) ψ) = F.field (o.rot 1 v) (pull h') χ at b
  rw [map_one, Module.End.one_apply] at b
  exact b

theorem field_lor (v : (S.theory j N).L) (A A' : SL2) (h h' : GoT.Test) (hA : A'.1 = A.1.map conj) (hh : ∀ x, h' (GoT.lorentz A x) = h x)
    (ψ : (S.theory j N).U.smooth) :
    (S.theory j N).U.lor A ((S.theory j N).field v h ψ) =
      ((S.theory j N).field ((S.theory j N).rot (A, A') v) h' ⟨(S.theory j N).U.lor A ψ, PoincareRep.lor_mem ψ.2 A⟩ : (S.theory j N).H) := by
  obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
  obtain ⟨ψ, rfl⟩ := S.e.surjective ψ
  let χ : F.domain := ⟨F.poincare 0 A ψ, S.wightman.poincare_domain _ _ _ ψ.2⟩
  change F.poincare 0 A (S.move (F.field v (pull h)) (S.e ψ)) =
    (S.move (F.field (o.rot (A,A') v) (pull h')) (S.e χ) : F.H)
  rw [move_apply, move_apply]
  refine S.wightman.covariant 0 A A' v (pull h) (pull h') ψ χ hA ?_ rfl
  intro x
  obtain ⟨z, rfl⟩ := pt.surjective x
  rw [pt_apply, zero_add, ← point_lorentz, pull_apply, pull_apply, hh]

private theorem spacelike_pull {f g : GoT.Test} (h : Spacelike f g) :
    ∀ x ∈ tsupport (pull f), ∀ y ∈ tsupport (pull g), Paper.lorentzForm (x-y) (x-y) < 0 := by
  have support (k : GoT.Test) (x : E4) (hx : pt x ∈ tsupport (pull k)) : x ∈ tsupport k := by
    have a : pt.symm (pt x) ∈ tsupport k := tsupport_comp_subset_preimage k pt.symm.continuous hx
    rwa [pt.symm_apply_apply] at a
  intro x hx y hy
  obtain ⟨x, rfl⟩ := pt.surjective x
  obtain ⟨y, rfl⟩ := pt.surjective y
  have a := h x (support f x hx) y (support g y hy)
  simp only [pt_apply]
  simp [Paper.lorentzForm, Paper.metric, Fin.sum_univ_four, point, spaceSq, Fin.sum_univ_three] at a ⊢
  linarith

private theorem parity_twice (o : Ops V) (v : V) : o.par (o.par v) = v := by
  rw [Ops.par, ← Module.End.mul_apply, ← map_mul]
  have a : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
  rw [a, map_one, Module.End.one_apply]

private theorem even_rep (v : S.Label) (hv : S.null.mapQ S.null o.par (S.null_rot (-1,-1)) v = v) :
    ∃ w, S.null.mkQ w = v ∧ o.par w = w := by
  obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
  change S.null.mkQ (o.par v) = S.null.mkQ v at hv
  refine ⟨(2 : ℂ)⁻¹ • (v + o.par v), ?_, ?_⟩
  · rw [map_smul, map_add, hv, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · rw [map_smul, map_add, parity_twice, add_comm]

private theorem odd_rep (v : S.Label) (hv : S.null.mapQ S.null o.par (S.null_rot (-1,-1)) v = -v) :
    ∃ w, S.null.mkQ w = v ∧ o.par w = -w := by
  obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
  change S.null.mkQ (o.par v) = -S.null.mkQ v at hv
  refine ⟨(2 : ℂ)⁻¹ • (v - o.par v), ?_, ?_⟩
  · rw [map_smul, map_sub, hv, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · rw [map_smul, map_sub, parity_twice, ← smul_neg, neg_sub]

theorem locality : Locality (S.theory j N) := by
  constructor
  · intro v w hv f g h
    obtain ⟨v, rfl, pv⟩ := S.even_rep v hv
    obtain ⟨w, rfl⟩ := S.null.mkQ_surjective w
    refine LinearMap.ext fun ψ => ?_
    obtain ⟨ψ, rfl⟩ := S.e.surjective ψ
    change S.move (F.field v (pull f)) (S.move (F.field w (pull g)) (S.e ψ)) =
      S.move (F.field w (pull g)) (S.move (F.field v (pull f)) (S.e ψ))
    simp only [move_apply, S.wightman.local_even v w _ _ (spacelike_pull h) pv]
  · intro v w hv hw f g h
    obtain ⟨v, rfl, pv⟩ := S.odd_rep v hv
    obtain ⟨w, rfl, pw⟩ := S.odd_rep w hw
    refine LinearMap.ext fun ψ => ?_
    obtain ⟨ψ, rfl⟩ := S.e.surjective ψ
    change S.move (F.field v (pull f)) (S.move (F.field w (pull g)) (S.e ψ)) =
      -S.move (F.field w (pull g)) (S.move (F.field v (pull f)) (S.e ψ))
    simp only [move_apply, S.wightman.local_odd v w _ _ (spacelike_pull h) pv pw, map_neg]

private theorem move_variation (Q : Module.End ℂ F.domain) (v w : V) (h : GoT.Test)
    (law : ∀ ψ, Q (F.field v (pull h) ψ) - F.field (o.par v) (pull h) (Q ψ) = F.field w (pull h) ψ) :
    S.move Q * S.move (F.field v (pull h)) - S.move (F.field (o.par v) (pull h)) * S.move Q =
      S.move (F.field w (pull h)) := by
  refine LinearMap.ext fun ψ => ?_
  obtain ⟨ψ, rfl⟩ := S.e.surjective ψ
  simp only [LinearMap.sub_apply, Module.End.mul_apply, move_apply, ← map_sub, law]

private theorem neg_variation {R : Type} [Ring R] {a b c d : R} (e : a * b - c * a = d) :
    -a * b - c * -a = -d := by
  rw [neg_mul, mul_neg, ← e]
  abel

theorem variation (α : Fin 2) (v : (S.theory j N).L) (h : GoT.Test) :
    (S.theory j N).Q α * (S.theory j N).field v h - (S.theory j N).field ((S.theory j N).par v) h * (S.theory j N).Q α =
        (S.theory j N).field ((S.theory j N).δ α v) h ∧
      (S.theory j N).Qb α * (S.theory j N).field v h - (S.theory j N).field ((S.theory j N).par v) h * (S.theory j N).Qb α =
        (S.theory j N).field ((S.theory j N).δb α v) h := by
  obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
  constructor
  · exact S.move_variation (S.Q α) v (δ α v) h (S.charges.variation α v (pull h))
  · change -S.move (S.Qstar α) * S.act (S.null.mkQ v) h -
        S.act (S.null.mkQ (o.par v)) h * -S.move (S.Qstar α) =
      S.act (-S.null.mkQ (δstar α v)) h
    rw [map_neg, LinearMap.neg_apply]
    exact neg_variation (S.move_variation (S.Qstar α) v (δstar α v) h
      (S.charges.variation_star α v (pull h)))

theorem labelSpaces (hg : Graded o j d δ δstar N) : LabelSpacesWithDim (S.theory j N) := by
  constructor
  · exact fun _ _ h => Submodule.map_mono (hg.mono h)
  · intro n
    haveI := hg.finite n
    change FiniteDimensional ℂ ((N.dim n).map S.null.mkQ)
    infer_instance
  · intro v
    obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
    obtain ⟨n, hn⟩ := hg.top v
    exact ⟨n, v, hn, rfl⟩
  · rintro μ n _ ⟨v, hv, rfl⟩
    exact ((N.dim (n + 2)).map S.null.mkQ).neg_mem ⟨d (index μ) v, hg.der _ _ _ hv, rfl⟩
  · rintro n _ ⟨v, hv, rfl⟩
    exact ⟨o.star v, hg.star n v hv, rfl⟩

theorem labelRotations (hg : Graded o j d δ δstar N) : LabelRotations (S.theory j N) := by
  constructor
  · rintro g n _ ⟨v, hv, rfl⟩
    exact ⟨o.rot g v, hg.rot g n v hv, rfl⟩
  · intro v ℓ
    obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
    exact o.polynomial v (ℓ.comp S.null.mkQ)

theorem variation_dim (hg : Graded o j d δ δstar N) (α : Fin 2) (n : ℕ) (v) (hv : v ∈ (S.theory j N).dim n) :
    (S.theory j N).δ α v ∈ (S.theory j N).dim (n + 1) ∧ (S.theory j N).δb α v ∈ (S.theory j N).dim (n + 1) := by
  obtain ⟨v, hv, rfl⟩ := hv
  obtain ⟨h₁, h₂⟩ := hg.variation α n v hv
  exact ⟨⟨δ α v, h₁, rfl⟩, ((N.dim (n + 1)).map S.null.mkQ).neg_mem ⟨δstar α v, h₂, rfl⟩⟩

/-- The adjoints of the multiplet: `φ` by the adjoint of the target, `J` by definition, `R` and `Θ` by hypothesis. -/
theorem mirror {o' : Ops (Field → ℂ)} (hl : TargetLabels o o' j) (hR : ∀ μ, o.star (N.R μ) - sg μ • N.R μ ∈ S.null)
    (hΘ : ∀ μ ν, o.star (N.Θ μ ν) - (sg μ * sg ν) • N.Θ μ ν ∈ S.null) : MirrorT (S.theory j N) := by
  constructor
  · refine ⟨1, one_ne_zero, ?_⟩
    change S.null.mkQ (o.star (j (unit (.bilinear true)))) = (1 : ℂ) • S.null.mkQ (j (unit (.bilinear false)))
    rw [one_smul, ← hl.star, unit, hl.target.star]
    congr 2
    funext l
    cases l with
    | bilinear u => cases u <;> simp [Paper.conjugation, unit]
    | strength => simp [Paper.conjugation, unit]
  · intro μ
    change S.null.mkQ (o.star (N.R μ)) = sg μ • S.null.mkQ (N.R μ)
    rw [← map_smul]
    exact (Submodule.Quotient.eq S.null).mpr (hR μ)
  · intro μ α
    change S.null.mkQ (o.star (N.J μ α)) = -(sg μ • -(sg μ • S.null.mkQ (o.star (N.J μ α))))
    rw [smul_neg, neg_neg, smul_smul, sg_sq, one_smul]
  · intro μ ν
    change S.null.mkQ (o.star (N.Θ μ ν)) = (sg μ * sg ν) • S.null.mkQ (N.Θ μ ν)
    rw [← map_smul]
    exact (Submodule.Quotient.eq S.null).mpr (hΘ μ ν)

end GapFromTarget.Dictionary.Sector
