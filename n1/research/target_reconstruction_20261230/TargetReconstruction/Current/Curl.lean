import TargetReconstruction.Current.Nodes
import TargetReconstruction.Cone.VarFlux
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The flux of a curl through a small box tends to zero
-/

namespace TargetReconstruction.Current
open MeasureTheory Filter Paper Cone Flux.Bump
open scoped Topology ContDiff
noncomputable section

namespace Curl

/-- Each coordinate derivative of a smooth function is smooth. -/
private theorem smoothPart {f : Space → ℂ} (h : ContDiff ℝ ∞ f) (v : Space) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ f p v) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

/-- Differentiating a row divergence gives the sum of its mixed derivatives. -/
private theorem rowDeriv {b : Fin 4 → Space → ℂ} (h : ∀ ρ, ContDiff ℝ ∞ (b ρ))
    (p v : Space) :
    fderiv ℝ (div b) p v = ∑ ρ, fderiv ℝ (fderiv ℝ (b ρ)) p v (axis ρ) := by
  unfold div
  rw [fderiv_fun_sum (fun ρ _ => (smoothPart (h ρ) (axis ρ)).differentiable (by simp) p),
    sum_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hd : ContDiff ℝ ∞ (fderiv ℝ (b ρ)) := (h ρ).fderiv_right (by simp)
  rw [fderiv_clm_apply (hd.differentiable (by simp) p) (differentiableAt_const (axis ρ))]
  simp

/-- Symmetry of second derivatives cancels the two orders of each index pair. -/
private theorem divDiv {a : Fin 4 → Fin 4 → Space → ℂ}
    (h : ∀ μ ρ, ContDiff ℝ ∞ (a μ ρ)) (ha : ∀ μ ρ, a μ ρ = -a ρ μ) (p : Space) :
    div (fun μ => div (a μ)) p = 0 := by
  change (∑ μ, fderiv ℝ (div (a μ)) p (axis μ)) = 0
  simp only [rowDeriv (h _)]
  apply neg_eq_self.mp
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hn : fderiv ℝ (a ρ μ) = -fderiv ℝ (a μ ρ) := by
    rw [ha ρ μ]
    funext q
    exact fderiv_neg
  rw [hn, fderiv_neg, neg_apply, neg_apply, neg_neg]
  exact (h μ ρ).contDiffAt.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) _ _

/-- The divergence theorem gives zero outward flux for a smooth antisymmetric potential. -/
private theorem smoothFlux {a : Fin 4 → Fin 4 → Space → ℂ}
    (h : ∀ μ ρ, ContDiff ℝ ∞ (a μ ρ)) (ha : ∀ μ ρ, a μ ρ = -a ρ μ)
    (c : Space) {r : ℝ} (hr : 0 < r) :
    fluxOut (fun μ => div (a μ)) c r = 0 := by
  have hd (μ : Fin 4) : ContDiff ℝ ∞ (div (a μ)) :=
    ContDiff.sum fun ρ _ => smoothPart (h μ ρ) (axis ρ)
  exact (box hd c hr).symm.trans (by simp [divDiv h ha])

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → Module.End ℂ V} {k : ℕ} {x : Fin k → Space} {u : Fin k → V}

/-- Where the multiplier is locally one, the row divergence inserts the differentiated labels. -/
private theorem insertRow (E : RightAngles o G) (hd : Derives G d)
    (hx : Function.Injective x) (J : Fin 4 → V) {g : Space → ℝ}
    (hz : ∀ j, g =ᶠ[𝓝 (x j)] 0) {p : Space} (hp : ∀ᶠ q in 𝓝 p, g q = 1) :
    div (fun ρ => g • Flux.Bump.corr G J x u ρ) p =
      G (k+1) (Fin.cons p x) (Fin.cons (∑ ρ, d ρ (J ρ)) u) := by
  have hne : p ∉ Set.range x := by
    rintro ⟨j, rfl⟩
    exact one_ne_zero (hp.self_of_nhds.symm.trans (hz j).eq_of_nhds)
  have hs := (G (k+1) (Fin.cons p x)).map_update_sum Finset.univ 0
    (fun ρ => d ρ (J ρ)) (Fin.cons (0 : V) u)
  simp only [Fin.update_cons_zero] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have he : g • Flux.Bump.corr G J x u ρ =ᶠ[𝓝 p] Flux.Bump.corr G J x u ρ := by
    filter_upwards [hp] with q hq
    simp [hq]
  have hdiff := (Variation.smoothInsert (J := J) (u := u) E hx hne ρ).differentiableAt (by simp)
  rw [he.fderiv_eq, ← hdiff.lineDeriv_eq_fderiv]
  have h := (hd ρ (J ρ) (k+1) 0 (Fin.cons (0 : V) u) (Fin.cons p x)
    (Fin.cons_injective_iff.mpr ⟨hne, hx⟩)).deriv
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  exact h

end Curl

/-- Excising the singularities leaves the curl unchanged on every sufficiently small box surface. -/
theorem curlNode : CurlNode := by
  intro V _ _ o G d E hd A hA k i u x hx
  obtain ⟨f, hf, hs, h₁, h₀⟩ := Variation.cutoff hx i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, small_cube h₁] with r hr' hbox
  have hr : 0 < r := hr'
  obtain ⟨g, hg, _, hz, _, he⟩ := excise (half_pos hr) hf hs h₀
  let a (μ ρ : Fin 4) := g • Flux.Bump.corr G (A μ) x u ρ
  have ha (μ ρ : Fin 4) : ContDiff ℝ ∞ (a μ ρ) :=
    smooth_mul (fun _ hp => Variation.smoothInsert E hx hp ρ) hg hz
  have hskew (μ ρ : Fin 4) : a μ ρ = -a ρ μ := by
    funext p
    have h := (G (k+1) (Fin.cons p x)).map_update_neg (Fin.cons (0 : V) u) 0 (A ρ μ)
    simp only [Fin.update_cons_zero] at h
    change g p • Flux.Bump.corr G (A μ) x u ρ p = -(g p • Flux.Bump.corr G (A ρ) x u μ p)
    unfold Flux.Bump.corr
    rw [hA μ ρ, h, smul_neg]
  refine (Curl.smoothFlux ha hskew (x i) hr).symm.trans ?_
  unfold fluxOut
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine setIntegral_congr_fun measurableSet_Icc fun z hz' => ?_
  have hone (t : ℝ) (ht : |t| = r) :
      ∀ᶠ q in 𝓝 (point (x i) (μ.insertNth t z)), g q = 1 := by
    have hout : (μ.insertNth t z : Coord) ∉ cube 4 (r/2) := by
      intro hm
      have hb := mem_cube.mp hm μ
      rw [Fin.insertNth_apply_same, ht] at hb
      exact (half_lt_self hr).not_ge hb
    exact (he _ hout).trans (show f =ᶠ[𝓝 (point (x i) (μ.insertNth t z))] (fun _ => 1)
      from hbox _ (face (x i) μ hz' ht).1)
  exact congrArg₂ (· - ·)
    (Curl.insertRow E hd hx (A μ) hz (hone r (abs_of_pos hr)))
    (Curl.insertRow E hd hx (A μ) hz (hone (-r) (by rw [abs_neg, abs_of_pos hr])))

end
end TargetReconstruction.Current
