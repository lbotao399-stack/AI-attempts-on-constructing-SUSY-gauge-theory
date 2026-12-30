import LatticeDag.XiKernel
import Recon.Compose.Points
import Recon.Proof.Rotations

/-! # `SpinPoints` and `BoostPoints` from their steps -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

open Plane

theorem spinPoints_of (h1 : MovesOfWords Label) (h2 : SpinWords Label) : SpinPoints Label := fun S G o ax K U Ω φ a q c κ hκ A hA av B B' e u =>
  h1 S G o ax K U Ω φ c κ hκ A hA av B B' (h2 S G o ax K U Ω φ a q c κ hκ A hA av B B' e u)

theorem boost_det (k : Fin 3) (z : ℂ) : (boost k z).det = 1 := by
  have := Complex.cosh_sq (z / 2)
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, boost0, boost1, boost2, Matrix.det_fin_two_of]
  · linear_combination this
  · linear_combination this + Complex.sinh (z / 2) ^ 2 * I_sq
  · linear_combination this

theorem boost_unitary (k : Fin 3) (t : ℝ) : boost k (t * I) ∈ unitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  rw [boost_half]
  exact half_unitary (by simp) t

/-- Each word can be turned by a unitary pair. -/
theorem exists_turned (o : Ops Label) (A B : SL2) (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) (hB : B.1 ∈ unitaryGroup (Fin 2) ℂ) (F : Wd Label) :
    ∃ F', Turned o A B F F' := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A B hA hB
  refine ⟨F.map fun p => (o.rot (A, B) p.1, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv p.2), ?_⟩
  rw [Turned, List.forall₂_map_right_iff, List.forall₂_same]
  refine fun p _ => ⟨rfl, fun x x' h => ?_⟩
  obtain rfl : x' = R x := euc_inj' (h.trans (hR x).symm)
  change p.2 (R.symm (R x)) = _
  rw [R.symm_apply_apply]

/-- Two functions, holomorphic in a strip, that agree at small imaginary points. -/
theorem strip_eq {δ : ℝ} (hδ : 0 < δ) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | |z.im| < δ}) (hg : DifferentiableOn ℂ g {z | |z.im| < δ})
    (h : ∀ t : ℝ, |t| < δ → f (t * I) = g (t * I)) (t : ℝ) : f t = g t := by
  have o : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have c : Convex ℝ {z : ℂ | |z.im| < δ} := by
    have : {z : ℂ | |z.im| < δ} = Complex.imLm ⁻¹' Metric.ball 0 δ := by ext; simp
    rw [this]; exact (convex_ball 0 δ).linear_preimage _
  have T : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h => ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
    · have k : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [Set.mem_singleton_iff, mul_eq_zero, I_ne_zero, or_false, Complex.ofReal_eq_zero] at h
      exact k.ne' h
  have small : ∀ᶠ n : ℕ in atTop, |1 / ((n : ℝ) + 1)| < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.abs.eventually_lt_const (by simpa using hδ)
  have := ((hf.sub hg).analyticOnNhd o).eqOn_zero_of_preconnected_of_frequently_eq_zero c.isPreconnected (z₀ := 0) (by simpa using hδ)
    (T.frequently (small.mono fun n hn => sub_eq_zero.mpr (h _ hn)).frequently) (show (t : ℂ) ∈ _ by simpa using hδ)
  exact sub_eq_zero.mp this

theorem boostPoints_of (h1 : MovesOfWords Label) (h2 : BoostFamily Label) : BoostPoints Label := by
  intro S G o ax K U Ω φ a _ c κ hκ A hA av k t B B' e b
  refine h1 S G o ax K U Ω φ c κ hκ A hA av B B' fun n V f pF y => ?_
  let At (t : ℝ) : SL2 := ⟨boost k t, boost_det k t⟩
  let Bt (t : ℝ) : SL2 := ⟨boost k (t * I), boost_det k _⟩
  let Bt' (t : ℝ) : SL2 := ⟨(boost k (t * I))ᵀ, by rw [Matrix.det_transpose, boost_det]⟩
  have uT (t : ℝ) : (Bt' t).1 ∈ unitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_unitaryGroup_iff'.mpr ?_
    have := congrArg Matrix.transpose (Matrix.mem_unitaryGroup_iff.mp (boost_unitary k t))
    rw [Matrix.transpose_mul, Matrix.transpose_one] at this
    exact this
  choose Ft hFt using fun t => exists_turned o (Bt t) (Bt' t) (boost_unitary k t) (uT t) (word V f)
  obtain ⟨δ, δ0, u, du, ur, ui⟩ := a.boosts k At Bt Bt' _ Ft (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) pF hFt
  obtain ⟨δ', δ'0, H⟩ := h2 S G o ax K U Ω φ c κ hκ A hA av k n V f pF
  obtain ⟨w, dw, wr, wi⟩ := H y
  have m := lt_min δ0 δ'0
  have s1 : {z : ℂ | |z.im| < min δ δ'} ⊆ {z | |z.im| < δ} := fun z (hz : |z.im| < _) => lt_of_lt_of_le hz (min_le_left _ _)
  have s2 : {z : ℂ | |z.im| < min δ δ'} ⊆ {z | |z.im| < δ'} := fun z (hz : |z.im| < _) => lt_of_lt_of_le hz (min_le_right _ _)
  have := strip_eq m (f := fun z => ⟪y, u z⟫_ℂ) (g := w)
    (((innerSL ℂ y).differentiable.comp_differentiableOn du).mono s1) (dw.mono s2)
    (fun s hs => by
      obtain ⟨p, q⟩ := lt_min_iff.mp hs
      change ⟪y, u _⟫_ℂ = _
      rw [(ui s p).2, wi s (Bt s) (Bt' s) (Ft s) q rfl rfl (hFt s)]) t
  rw [← wr t B B' b e, ← this]
  change _ = ⟪y, u t⟫_ℂ
  rw [ur t, show At t = B from Subtype.ext b.symm]

end Recon
