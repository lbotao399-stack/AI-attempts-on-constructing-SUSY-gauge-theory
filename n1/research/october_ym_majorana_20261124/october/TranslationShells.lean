-- SPDX-License-Identifier: Apache-2.0
import WardFormulationAudit
import YM.Push.STRESS_FLUX.Annular

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Table Set Filter MeasureTheory
open scoped Topology ContDiff

variable {G : Gauge} {C : Family G} {o : Extraction.Order}
    {S : Table C.book} (F : Spec.Final C o S)

/-- A fixed admissible translation shell agrees with the coordinate
derivative on a neighborhood, with arbitrary exterior fields and phase. -/
theorem translation_shell_germ (i : F.α.space.X) {n d : ℕ}
    {x : Points (n + 1)} (hx : x ∈ conf (n + 1)) (q : Fin n → S.Tag)
    {χ : E4 → ℝ} (hχ : Window x χ) (b : Axis) (B : S.Field d) :
    (fun z => shellGrad (F.α.ensemble i) F.sector.energy χ b z q B)
      =ᶠ[𝓝 x] Points.gradient 0 b
        (fun z => S.useAt (F.α.ensemble i) z (Fin.cons ⟨d, B⟩ q)) := by
  filter_upwards [(conf_open _).mem_nhds hx, StressFlux.Annular.window_open hχ]
    with z hz hzχ
  exact YMReview.WardAudit.phase_translation_derivative F i hz q hzχ b B

/-- Differentiating the integrated shell in the central coordinate agrees
with the translation shell on the differentiated quotient field. -/
theorem translation_shell_derivative (i : F.α.space.X) {n d : ℕ}
    {x : Points (n + 1)} (hx : x ∈ conf (n + 1)) (q : Fin n → S.Tag)
    {χ ψ : E4 → ℝ} (hχ : Window x χ) (hψ : Window x ψ) (a b : Axis)
    (B : S.Field d) :
    Points.gradient 0 a
      (fun z => shellGrad (F.α.ensemble i) F.sector.energy ψ b z q B) x =
    shellGrad (F.α.ensemble i) F.sector.energy χ a x q
      (F.sector.derivatives.deriv d b B) := by
  refine Eq.trans ?_ (YMReview.WardAudit.phase_translation_derivative F i hx q hχ a
    (F.sector.derivatives.deriv d b B)).symm
  apply Analysis.GermD
  filter_upwards [(conf_open _).mem_nhds hx, StressFlux.Annular.window_open hψ]
    with z hz hzψ
  exact (F.phase.phase.flux i).translation hz q hzψ b d B

/-- The two central-coordinate actions of the normalized stress shell
commute on the original separated correlation kernels. -/
theorem translation_shell_commutes (i : F.α.space.X) {n d : ℕ}
    {x : Points (n + 1)} (hx : x ∈ conf (n + 1)) (q : Fin n → S.Tag)
    {χ ψ : E4 → ℝ} (hχ : Window x χ) (hψ : Window x ψ) (a b : Axis)
    (B : S.Field d) :
    Points.gradient 0 a
      (fun z => shellGrad (F.α.ensemble i) F.sector.energy ψ b z q B) x =
    Points.gradient 0 b
      (fun z => shellGrad (F.α.ensemble i) F.sector.energy χ a z q B) x := by
  let f := fun z : Points (n+1) => S.useAt (F.α.ensemble i) z (Fin.cons ⟨d, B⟩ q)
  have hf : ContDiffAt ℝ ∞ f x :=
    (S.class_smooth _ (F.phase.phase.states i).smooth _ x hx).contDiffAt
      ((conf_open _).mem_nhds hx)
  exact (Analysis.GermD _ (translation_shell_germ F i hx q hψ b B)).trans
    ((Analysis.commuteD (hf.of_le (show ((↑(2 : ℕ)) : WithTop ℕ∞) ≤ ∞ from
      WithTop.coe_le_coe.mpr le_top)) (Points.direction 0 a) (Points.direction 0 b)).trans
     (Analysis.GermD _ (translation_shell_germ F i hx q hχ a B)).symm)

/-- The iteration of two genuinely integrated stress insertions on separated
windows equals the translation on the differentiated central field. -/
theorem nested_translation_shells (i : F.α.space.X) {n d : ℕ}
    {x : Points (n + 1)} (hx : x ∈ conf (n + 1)) (q : Fin n → S.Tag)
    {χ ψ : E4 → ℝ} (hχ : Window x χ)
    (hn : ∀ (u : Axis) (y : E4), Analysis.D (basis u) χ y ≠ 0 →
      Window (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x)) ψ)
    (a b : Axis) (B : S.Field d) :
    - ∑ u : Axis, ∫ y : E4, ((Analysis.D (basis u) χ y : ℝ) : ℂ) *
      shellGrad (F.α.ensemble i) F.sector.energy ψ b
        (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x))
        (Fin.cons ⟨4, F.sector.energy u a⟩ q) B =
    shellGrad (F.α.ensemble i) F.sector.energy χ a x q
      (F.sector.derivatives.deriv d b B) := by
  unfold shellGrad at ⊢
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro u _
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : Analysis.D (basis u) χ y = 0
  · simp [h]
  have hy := Work.A01.separated_of_D hx hχ h
  have hz := Points.rearrange_in (Work.A01.exchangeFirst n) hy
  congr 1
  change shellGrad _ _ _ _ _ _ _ = _
  rw [(F.phase.phase.flux i).translation hz _ (hn u y h) b d B]
  let W : Fin (n+2) → S.Tag :=
    Fin.cons ⟨4, F.sector.energy u a⟩
      (Fin.cons ⟨d+1, F.sector.derivatives.deriv d b B⟩ q)
  have hperm := S.class_perm _ (F.phase.phase.states i).laws.toSymmetric
    (Work.A01.exchangeFirst n) hy W
  convert hperm using 2
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [W, Work.A01.exchangeFirst]
  · refine Fin.cases ?_ (fun k => ?_) l
    · simp [W, Work.A01.exchangeFirst]
    · simp only [W, Function.comp_apply, Work.A01.exchangeFirst]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k.succ)
        (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero k))]
      simp

/-- Every separated point set and every admissible outer window admits an
inner window common to all four tensor directions and every outer integration
point with a nonzero test derivative. -/
theorem nested_translation_windows {n : ℕ} {x : Points (n+1)}
    (hx : x ∈ conf (n+1)) {χ : E4 → ℝ} (hχ : Window x χ) :
    ∃ ψ : E4 → ℝ, Window x ψ ∧ ∀ (u : Axis) (y : E4),
      Analysis.D (basis u) χ y ≠ 0 →
      Window (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x)) ψ := by
  let A : Set E4 := (Set.range fun j : Fin n => x j.succ)ᶜ ∩
    (tsupport (fderiv ℝ χ))ᶜ
  have h₁ : x 0 ∈ (Set.range fun j : Fin n => x j.succ)ᶜ := by
    rintro ⟨j, hj⟩
    exact Fin.succ_ne_zero j ((show Function.Injective x.ofLp from hx) hj)
  have h₂ : x 0 ∉ tsupport (fderiv ℝ χ) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hχ.2.2.1.eventuallyEq_nhds] with y hy
    simp [hy.fderiv_eq]
  have hA : A ∈ 𝓝 (x 0) :=
    inter_mem ((Set.finite_range _).isClosed.isOpen_compl.mem_nhds h₁)
      ((isClosed_tsupport _).isOpen_compl.mem_nhds h₂)
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hA
  let ψ : ContDiffBump (x 0) := ⟨r/2,r,by positivity,by linarith⟩
  have hw : Window x (ψ : E4 → ℝ) := by
    refine ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.eventuallyEq_one, fun j hj => ?_⟩
    rw [ψ.tsupport_eq] at hj
    exact (hs hj).1 ⟨j,rfl⟩
  refine ⟨ψ,hw,fun u y hy => ?_⟩
  let X := Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x)
  have hX : X 0 = x 0 := by simp [X, Points.rearrange_at, Work.A01.exchangeFirst, Points.cons]
  change Window X (ψ : E4 → ℝ)
  refine ⟨hw.1, hw.2.1, by rw [hX]; exact hw.2.2.1, fun j => ?_⟩
  change Points.tail X j ∉ tsupport (ψ : E4 → ℝ)
  rw [show Points.tail X = _ from Work.A01.exchange_positions x y]
  refine Fin.cases ?_ (fun k => hw.2.2.2 k) j
  change y ∉ tsupport (ψ : E4 → ℝ)
  rw [ψ.tsupport_eq]
  intro h
  have hz := notMem_tsupport_iff_eventuallyEq.mp (hs h).2
  exact hy (by simp [Analysis.D, hz.self_of_nhds])

end YM.OctoberReview
#print axioms YM.OctoberReview.translation_shell_germ
#print axioms YM.OctoberReview.translation_shell_derivative
#print axioms YM.OctoberReview.translation_shell_commutes
#print axioms YM.OctoberReview.nested_translation_shells
#print axioms YM.OctoberReview.nested_translation_windows
