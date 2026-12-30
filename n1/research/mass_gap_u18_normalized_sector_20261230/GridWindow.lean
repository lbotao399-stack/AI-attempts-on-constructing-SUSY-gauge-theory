import PhysicalSector.GridReading

/-! A single signed comparison of finite sums. Both a period and a
coupling can be chosen afresh at every cutoff. No sign of the
unsuccessful readings and no zero-free complex disk are required. -/
noncomputable section
open Filter Set GoT LatticeGap LatticeGap.Xi LatticeDag.Energy
namespace PhysicalSector

variable {fam : CouplingFamily} {G : Grids} {u : Bare fam} {I : Set ℝ}

/-- Compare the undivided integrals after clearing A. The finite list
is allowed to depend on N within the chosen finite window of periods. -/
def GridWindows (G : Grids) (u : Bare fam) (I : Set ℝ) : Prop :=
  ∃ d > (0 : ℝ), ∃ C > (0 : ℝ), ∀ m : ℕ, ∃ J : Finset ℕ, (∀ i ∈ J, m ≤ i) ∧
    ∀ᶠ N in atTop, ∃ L : Finset (ℕ × ℝ), L.Nonempty ∧
      (∀ t ∈ L, t.1 ∈ J ∧ t.2 ∈ I) ∧
      d * (∑ t ∈ L, (G.denominator (fam := fam) t.1 N (u.b t.1 N t.2)).re) ≤
        ∑ t ∈ L, (G.Z t.1 N t.2)^2 * (G.numerator (fam := fam) t.1 N (u.b t.1 N t.2)).re ∧
      ∀ t ∈ L, ∀ x ∈ I, DifferentiableAt ℝ (G.Z t.1 N) x ∧
        |G.variation u t.1 N x| ≤ C * (G.denominator (fam := fam) t.1 N (u.b t.1 N x)).re ^ 2

theorem GridWindows.readings (w : GridWindows G u I) (rate : CouplingRate u.disk)
    (sub : I ⊆ fam.I) : RealReadings I (G.reading u) := by
  obtain ⟨d, hd, C, hC, w⟩ := w
  refine ⟨d, hd, C, hC, fun m => ?_⟩
  obtain ⟨J, later, h⟩ := w m
  refine ⟨J, later, ?_⟩
  filter_upwards [h] with N ⟨L, ne, ok, bound, v⟩
  have good : ∃ t ∈ L, d ≤ G.reading u t.1 N t.2 := by
    by_contra! small
    rw [Finset.mul_sum] at bound
    apply (not_lt.mpr bound)
    exact Finset.sum_lt_sum_of_nonempty ne fun t ht =>
      (div_lt_iff₀ (G.positive u t.1 N (sub (ok t ht).2))).mp (small t ht)
  obtain ⟨t, ht, success⟩ := good
  have derivs (x : ℝ) (hx : x ∈ I) := G.derivative u rate t.1 N (sub hx) (v t ht x hx).1
  refine ⟨t.1, (ok t ht).1, ⟨t.2, (ok t ht).2, success⟩,
    fun x hx => (derivs x hx).differentiableAt, fun x hx => ?_⟩
  have pos := pow_pos (G.positive u t.1 N (sub hx)) 2
  rw [(derivs x hx).deriv, Real.norm_eq_abs, abs_div, abs_of_pos pos]
  exact (div_le_iff₀ pos).mpr (v t ht x hx).2

#print axioms PhysicalSector.GridWindows
#print axioms PhysicalSector.GridWindows.readings
end PhysicalSector
