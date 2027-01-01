import SectorGap.Cluster
import SectorGap.FinitePrice

/-!
# Exact cost of the two-point tests

At fixed separations one may send the reflection height to infinity.
The lower bound by the integrated squared errors is then sharp. This
also gives a way back from sector estimates to finite mixed readings.
-/

noncomputable section
open scoped InnerProductSpace Topology
open MeasureTheory Filter GoT LatticeGap LatticeDag LatticeDag.FieldNodes

namespace SectorGap.Point

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {D : Decomposition M.T} {Y : D.Λ → Family M.T.L}

def error (M : Mixture) (D : Decomposition M.T) (Y : D.Λ → Family M.T.L)
    (V : Fin 6 → Label) (L : Six) (r s : ℝ) (i : Index) :=
  ∫ a, ‖target L i - read M (Y a) V i r s‖ ^ 2 ∂D.μ

theorem exact_loss {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
    (c : ℂ) {U : Λ → ℂ} (hi : Integrable U μ) (hs : Integrable (fun x => ‖U x‖^2) μ) :
    (∫ a, ‖c - U a‖ ^ 2 ∂μ) =
      ‖c‖^2 - 2 * ⟪c, ∫ a, U a ∂μ⟫_ℝ + ∫ a, ‖U a‖^2 ∂μ := by
  have u : Integrable (fun a => ⟪c, U a⟫_ℝ) μ := hi.const_inner c
  have u' : (∫ _ : Λ, ‖c‖ ^ 2 ∂μ) = ‖c‖ ^ 2 := by simp [integral_const, measureReal_def]
  simp_rw [norm_sub_sq_real]
  rw [integral_add ((integrable_const (‖c‖^2)).sub' (u.const_mul (2 : ℝ))) hs,
    integral_sub (integrable_const (‖c‖^2)) (u.const_mul (2 : ℝ)), u', integral_const_mul, integral_inner hi]

theorem sharp (B : Built S G o M) (ops : Operators M.T) (hD : Decomposes D)
    (hY : ∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (Y a k V))
    (V : Fin 6 → Label) (L : Six) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (i : Index) :
    (∀ t, error M D Y V L r s i ≤ term (Profiles.evaluate G) o.star V L r s t i) ∧
    Tendsto (fun t : ℕ => term (Profiles.evaluate G) o.star V L r s (t+1) i)
      atTop (𝓝 (error M D Y V L r s i)) := by
  haveI := D.prob
  let f (a) := read M (Y a) V i r s
  let g (t : ℕ) (a) := normTest M (Y a) o V i r s t
  have a := read_mean B ops hD hY V i hr hs
  have b := reflected_mean B ops hD hY V i hr hs
  have u (t) : ∀ᵐ x ∂D.μ, ‖f x‖ ^ 2 ≤ g t x := by
    filter_upwards [hD.operators,hY] with x hx hy
    exact bounds B (D.F x) hx (Y x) hy V i hr hs t
  have c : ∀ᵐ x ∂D.μ, (∀ t, ‖g (t+1) x‖ ≤ g 0 x) ∧
      Tendsto (fun t => g (t+1) x) atTop (𝓝 (‖f x‖^2)) := by
    filter_upwards [hD.operators,hD.unique,hY] with x hx un hy
    exact sector_limit B (D.F x) hx un (Y x) hy V i hr hs
  have v : Integrable (fun x => ‖f x‖^2) D.μ := by
    have m := a.1.aestronglyMeasurable.norm
    refine (b 0).1.mono' (by simpa only [f,sq] using m.mul m) ?_
    filter_upwards [u 0] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg (‖f x‖ : ℝ))]
  constructor
  · intro t
    have h := (loss (target L i) a.1 (b t).1 (u t)).2
    rw [a.2,(b t).2] at h
    exact h
  · have l : Tendsto (fun t => ∫ x, g (t+1) x ∂D.μ) atTop (𝓝 (∫ x, ‖f x‖^2 ∂D.μ)) :=
      tendsto_integral_of_dominated_convergence (g 0)
        (fun t => (b (t+1)).1.aestronglyMeasurable) (b 0).1
        (fun t => c.mono fun _ h => h.1 t) (c.mono fun _ h => h.2)
    unfold term error
    rw [exact_loss _ a.1 v, a.2]
    refine tendsto_const_nhds.add (l.congr fun t => ?_)
    exact (b (t+1)).2

theorem sharp_price (B : Built S G o M) (ops : Operators M.T) (hD : Decomposes D)
    (hY : ∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (Y a k V))
    (V : Fin 6 → Label) (L : Six) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∀ t, (∑ i, error M D Y V L r s i) ≤ price (Profiles.evaluate G) o.star V L r s t) ∧
    Tendsto (fun t : ℕ => price (Profiles.evaluate G) o.star V L r s (t+1)) atTop
      (𝓝 (∑ i, error M D Y V L r s i)) := by
  have h := sharp B ops hD hY V L hr hs
  exact ⟨fun t => Finset.sum_le_sum fun i _ => (h i).1 t,
    tendsto_finset_sum Finset.univ fun i _ => (h i).2⟩

end SectorGap.Point

#print axioms SectorGap.Point.exact_loss
#print axioms SectorGap.Point.sharp
#print axioms SectorGap.Point.sharp_price
