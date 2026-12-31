import TargetShortDistance.Gram

/-! The matrix test and the two consecutive limits for a reflected quadratic form. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {s : Scales} (a : Running s)

theorem coeff_conv (u : IJ) :
    Tendsto (fun n => coeff (a.coeff n) u) atTop (𝓝 (coeff a.limitRow u)) :=
  (Complex.continuous_conj.continuousAt.tendsto.comp (a.limit u.1)).mul (a.limit u.2)

theorem contraction_conv {X : ℕ → Array2} {A : Array2}
    (h : ∀ u, Tendsto (fun n => X n u) atTop (𝓝 (A u))) :
    Tendsto (fun n => contraction (a.coeff n) (X n)) atTop
      (𝓝 (contraction a.limitRow A)) :=
  tendsto_finsetSum _ fun u _ => (coeff_conv a u).mul (h u)

theorem diagonal_conv {Y : ℕ → Array4} {D : Array4}
    (h : ∀ u t, Tendsto (fun n => Y n u t) atTop (𝓝 (D u t))) :
    Tendsto (fun n => both (a.coeff n) (Y n)) atTop (𝓝 (both a.limitRow D)) := by
  apply tendsto_finsetSum
  intro u _
  apply tendsto_finsetSum
  intro t _
  exact ((Complex.continuous_conj.continuousAt.tendsto.comp
    (coeff_conv a u)).mul (coeff_conv a t)).mul (h u t)

theorem cluster_conv {D : ℕ → Array4} {A : Array2}
    (h : ∀ u t, Tendsto (fun k => D k u t) atTop (𝓝 (conj (A u) * A t))) :
    Tendsto (fun k => (both a.limitRow (D k)).re) atTop
      (𝓝 (‖contraction a.limitRow A‖^2)) := by
  have h' : Tendsto (fun k => both a.limitRow (D k)) atTop
      (𝓝 (both a.limitRow (separate A))) := by
    apply tendsto_finsetSum
    intro u _
    apply tendsto_finsetSum
    intro t _
    exact tendsto_const_nhds.mul (h u t)
  rw [factorize] at h'
  exact Complex.continuous_re.continuousAt.tendsto.comp h'

end
end TargetReconstruction.ShortTest
