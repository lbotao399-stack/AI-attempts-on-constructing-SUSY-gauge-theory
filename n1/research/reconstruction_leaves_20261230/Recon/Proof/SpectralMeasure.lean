import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Recon.Stmt.Central
import Recon.Proof.SpectralGns

/-! # The node `SpectralMeasure`

The closed star algebra `A` of the operators `c n` is commutative, so it is `C(X)` with `X` compact (Gelfand). With `J : L²(X, m) ≃ K` of
`SpectralGns` and `γ x n = c n (x)`, the measure on the labels `ℕ → ℂ` is the image of `m` under `γ`, and `p E` is the
multiplication by the indicator of `γ⁻¹ E`. -/

noncomputable section

open scoped InnerProductSpace Topology ComplexConjugate ENNReal
open MeasureTheory Filter

namespace Recon.Spectral

section Labels

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [T2Space X] [CompleteSpace K] in
/-- The vectors `J 1_{γ⁻¹ E}` are total if the vectors `J γ_n` are. -/
theorem dense_labels (Ω : K) {m : Measure X} [IsFiniteMeasure m] (J : Lp ℂ 2 m ≃ₗᵢ[ℂ] K) (γ : ℕ → C(X, ℂ)) {g : X → ℕ → ℂ}
    (hg : ∀ x n, g x n = γ n x) (mg : Measurable g) (one : (J.symm Ω : Lp ℂ 2 m) =ᵐ[m] fun _ => 1)
    (h : Dense (Submodule.span ℂ (Set.range fun n => J (ContinuousMap.toLp 2 m ℂ (γ n))) : Set K)) :
    Dense (Submodule.span ℂ {w | ∃ E, MeasurableSet E ∧ w = J (cut m (g ⁻¹' E) (J.symm Ω))} : Set K) := by
  let W := (Submodule.span ℂ {w | ∃ E, MeasurableSet E ∧ w = J (cut m (g ⁻¹' E) (J.symm Ω))}).topologicalClosure
  have mp : MeasurePreserving g m (m.map g) := ⟨mg, rfl⟩
  let i := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) g mp
  haveI : IsFiniteMeasure (m.map g) := Measure.isFiniteMeasure_map m g
  have key : ∀ φ : Lp ℂ 2 (m.map g), J (i φ) ∈ W := by
    refine Lp.induction (by norm_num) _ ?_ ?_ ?_
    · intro c s hs hc
      have e : i (Lp.simpleFunc.indicatorConst 2 hs hc.ne c : Lp ℂ 2 (m.map g)) = c • cut m (g ⁻¹' s) (J.symm Ω) := by
        apply Lp.ext
        have a := Lp.coeFn_compMeasurePreserving (Lp.simpleFunc.indicatorConst 2 hs hc.ne c : Lp ℂ 2 (m.map g)) mp
        have b : ((Lp.simpleFunc.indicatorConst 2 hs hc.ne c : Lp ℂ 2 (m.map g)) : (ℕ → ℂ) → ℂ) =ᵐ[m.map g] s.indicator fun _ => c := by
          rw [Lp.simpleFunc.coe_indicatorConst]; exact indicatorConstLp_coeFn
        filter_upwards [a, mp.quasiMeasurePreserving.ae_eq_comp b, Lp.coeFn_smul c (cut m (g ⁻¹' s) (J.symm Ω)), cut_ae (mg hs) (J.symm Ω), one]
          with x a1 a2 a3 a4 a5
        refine a1.trans (a2.trans ?_)
        rw [a3, Pi.smul_apply, a4]
        by_cases hx : g x ∈ s <;> simp [hx, a5]
      rw [e, map_smul]
      exact W.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, hs, rfl⟩))
    · intro f f' hf hf' _ a b
      rw [map_add, map_add]; exact W.add_mem a b
    · exact (Submodule.isClosed_topologicalClosure _).preimage (J.continuous.comp i.continuous)
  have le : Submodule.span ℂ (Set.range fun n => J (ContinuousMap.toLp 2 m ℂ (γ n))) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    have c := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m (γ n)
    have L0 : MemLp ((fun l : ℕ → ℂ => l n) ∘ g) 2 m := by
      refine (memLp_congr_ae (c.trans (.of_forall fun x => ?_))).1 (Lp.memLp _)
      exact (hg x n).symm
    have L1 : MemLp (fun l : ℕ → ℂ => l n) 2 (m.map g) :=
      (memLp_map_measure_iff (measurable_pi_apply n).aestronglyMeasurable mg.aemeasurable).2 L0
    have e : i L1.toLp = ContinuousMap.toLp 2 m ℂ (γ n) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving L1.toLp mp, mp.quasiMeasurePreserving.ae_eq_comp L1.coeFn_toLp, c] with x a1 a2 a3
      exact a1.trans (a2.trans ((hg x n).trans a3.symm))
    change J _ ∈ W
    rw [← e]; exact key _
  have := h.mono (show _ ⊆ (W : Set K) from le)
  rw [Submodule.topologicalClosure_coe] at this
  exact dense_closure.1 this

end Labels

/-- Commuting with the generators passes to the closed star algebra. -/
theorem comm_closure {B : Type*} [CStarAlgebra B] {s : Set B} (b : B) (h : ∀ a ∈ s, b * a = a * b) (h' : ∀ a ∈ s, b * star a = star a * b) :
    ∀ a ∈ (StarAlgebra.adjoin ℂ s).topologicalClosure, b * a = a * b := by
  have cl : IsClosed {a : B | b * a = a * b} := isClosed_eq (by fun_prop) (by fun_prop)
  refine fun a ha => cl.closure_subset_iff.2 (fun a (ha : a ∈ StarAlgebra.adjoin ℂ s) => ?_) ha
  have : b * a = a * b ∧ b * star a = star a * b := by
    induction ha using StarAlgebra.adjoin_induction with
    | mem x hx => exact ⟨h x hx, h' x hx⟩
    | algebraMap r => rw [← algebraMap_star_comm]; exact ⟨(Algebra.commutes _ _).symm, (Algebra.commutes _ _).symm⟩
    | add x y _ _ hx hy => rw [star_add]; exact ⟨by rw [mul_add, add_mul, hx.1, hy.1], by rw [mul_add, add_mul, hx.2, hy.2]⟩
    | mul x y _ _ hx hy =>
      rw [star_mul]
      exact ⟨by rw [← mul_assoc, hx.1, mul_assoc, hy.1, mul_assoc], by rw [← mul_assoc, hy.2, mul_assoc, hx.2, mul_assoc]⟩
    | star x _ hx => rw [star_star]; exact ⟨hx.2, hx.1⟩
  exact this.1

/-- Gelfand's theorem for the closed star algebra of commuting normal elements. -/
theorem exists_gelfand {B : Type} [CStarAlgebra B] (c : ℕ → B) (h : ∀ n m, c n * c m = c m * c n) (h' : ∀ n m, star (c n) * c m = c m * star (c n)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (π : C(X, ℂ) →⋆ₐ[ℂ] B) (γ : ℕ → C(X, ℂ)), (∀ n, π (γ n) = c n) ∧
      ∀ b : B, (∀ n, b * c n = c n * b) → (∀ n, b * star (c n) = star (c n) * b) → ∀ f, b * π f = π f * b := by
  let S := (StarAlgebra.adjoin ℂ (Set.range c)).topologicalClosure
  have com (b : B) (h1 : ∀ n, b * c n = c n * b) (h2 : ∀ n, b * star (c n) = star (c n) * b) : ∀ a ∈ S, b * a = a * b :=
    comm_closure b (by rintro _ ⟨n, rfl⟩; exact h1 n) (by rintro _ ⟨n, rfl⟩; exact h2 n)
  have mem (n) : c n ∈ S := StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨n, rfl⟩)
  have cS (x : B) (hx : x ∈ S) : ∀ y ∈ S, x * y = y * x := com x (fun n => (com (c n) (h n) (fun m => (h' m n).symm) x hx).symm) fun n =>
    (com (star (c n)) (h' n) (fun m => by rw [← star_mul, ← star_mul, h]) x hx).symm
  haveI : IsClosed (S : Set B) := StarSubalgebra.isClosed_topologicalClosure _
  letI : CommCStarAlgebra S :=
    { (inferInstance : CStarAlgebra S) with
      mul_comm := fun x y => Subtype.ext (cS x x.2 y y.2) }
  let G := gelfandStarTransform S
  refine ⟨WeakDual.characterSpace ℂ S, inferInstance, inferInstance, inferInstance, S.subtype.comp (G.symm : _ →⋆ₐ[ℂ] S), fun n => G ⟨c n, mem n⟩,
    fun n => ?_, fun b h1 h2 f => com b h1 h2 _ (G.symm f).2⟩
  change ((G.symm (G ⟨c n, mem n⟩) : S) : B) = c n
  rw [G.symm_apply_apply]

end Recon.Spectral

namespace Recon

open Spectral

theorem spectralMeasure : SpectralMeasure := by
  intro K _ _ _ Ω c hΩ h h' dn
  obtain ⟨X, _, _, _, π, γ, hγ, com⟩ := exists_gelfand c h h'
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨m, fin, reg, hm⟩ := exists_measure π Ω
  have cyc : DenseRange fun f => π f Ω := by
    let F : C(X, ℂ) →ₗ[ℂ] K := { toFun := fun f => π f Ω, map_add' := fun f g => by simp, map_smul' := fun c f => by simp }
    refine Dense.mono ?_ dn
    change _ ⊆ ((LinearMap.range F : Submodule ℂ K) : Set K)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨γ n, congrArg (fun a : K →L[ℂ] K => a Ω) (hγ n)⟩
  obtain ⟨J, hJ⟩ := exists_iso π Ω hm cyc
  have J1 : J.symm Ω = ContinuousMap.toLp 2 m ℂ 1 := by
    refine J.injective ?_
    rw [J.apply_symm_apply, hJ, map_one, ContinuousLinearMap.one_apply]
  have one : (J.symm Ω : Lp ℂ 2 m) =ᵐ[m] fun _ => 1 := by
    rw [J1]; exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m 1
  let g : X → ℕ → ℂ := fun x n => γ n x
  have mg : Measurable g := measurable_pi_lambda _ fun n => (γ n).continuous.measurable
  let p : Set (ℕ → ℂ) → K →L[ℂ] K := fun E =>
    (J.toContinuousLinearEquiv : Lp ℂ 2 m →L[ℂ] K) ∘L cut m (g ⁻¹' E) ∘L (J.symm.toContinuousLinearEquiv : K →L[ℂ] Lp ℂ 2 m)
  have hp (E v) : p E v = J (cut m (g ⁻¹' E) (J.symm v)) := rfl
  have total : ∀ E, MeasurableSet E → ⟪Ω, p E Ω⟫_ℂ = ((m.map g E).toReal : ℂ) := fun E hE => by
    rw [hp, ← J.symm.inner_map_map, J.symm_apply_apply, L2.inner_def, Measure.map_apply mg hE]
    trans ∫ x, (g ⁻¹' E).indicator (fun _ => (1 : ℂ)) x ∂m
    · refine integral_congr_ae ?_
      filter_upwards [one, cut_ae (mg hE) (J.symm Ω)] with x a b
      rw [b, a]
      by_cases hx : x ∈ g ⁻¹' E
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, a]; simp
      · rw [Set.indicator_of_not_mem hx, Set.indicator_of_not_mem hx, inner_zero_right]
    · rw [integral_indicator (mg hE)]; simp [Measure.real]
  refine ⟨ℕ → ℂ, inferInstance, inferInstance, m.map g, p, ⟨?_⟩, fun E hE v w => ?_, fun E E' hE hE' v => ?_, fun v => ?_, fun E hE d v => ?_, total,
    fun E hE b h1 h2 => ?_, ?_⟩
  · have := total _ MeasurableSet.univ
    rw [hp, Set.preimage_univ, cut_univ, J.apply_symm_apply, inner_self_eq_norm_sq_to_K, hΩ] at this
    have t : (m.map g Set.univ).toReal = 1 := Complex.ofReal_injective (by rw [← this]; simp)
    exact (ENNReal.toReal_eq_one_iff _).1 t
  · rw [hp, hp, ← J.symm.inner_map_map, J.symm_apply_apply, cut_symm (mg hE), ← J.inner_map_map, J.apply_symm_apply]
  · rw [hp, hp, hp, J.symm_apply_apply, cut_inter (mg hE) (mg hE')]; rfl
  · rw [hp, Set.preimage_univ, cut_univ, J.apply_symm_apply]
  · simp only [hp, Set.preimage_iUnion]
    exact (cut_sum (fun n => mg (hE n)) (fun i j hij => (d hij).preimage g) (J.symm v)).mapL (J.toContinuousLinearEquiv : Lp ℂ 2 m →L[ℂ] K)
  · ext v
    exact iso_comm π Ω J hJ b (fun f v => congrArg (fun a : K →L[ℂ] K => a v) (com b h1 h2 f)) (mg hE) v
  · refine dense_labels Ω J γ (fun _ _ => rfl) mg one ?_
    convert dn using 5 with n
    rw [hJ, hγ]

example : SpectralMeasure := spectralMeasure

end Recon
