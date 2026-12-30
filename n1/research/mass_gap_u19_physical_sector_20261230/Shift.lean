import PhysicalSector.Bare

/-! The period shift can be checked by comparing only bare couplings.
The intervening real displacement is unique. -/
noncomputable section
open Filter Set LatticeGap LatticeDag.Energy
namespace PhysicalSector

variable {fam : CouplingFamily} {l K : ℕ} {C₁ : ℝ}

theorem bare_strict (fam : CouplingFamily) (i N : ℕ) :
    StrictMonoOn (fun x => (fam.tr x).β i N) fam.I := by
  obtain ⟨c, hc, _, h⟩ := fam.rate
  intro x hx y hy lt
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr lt)).trans_le (h i N x hx y hy lt.le).1)

theorem bare_continuous (u : Bare fam) (rate : CouplingRate u.disk) (i N : ℕ) :
    ContinuousOn (fun x => (fam.tr x).β i N) fam.I := by
  obtain ⟨_, h⟩ := rate
  have m : MapsTo Complex.ofReal fam.I (Metric.ball (0 : ℂ) u.R) := by
    intro x hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (u.lo.trans hx.1)]
    exact hx.2.trans_lt (u.hi.trans_lt (by linarith [u.pos]))
  have c : ContinuousOn (u.b i N) (Metric.ball 0 u.R) := (h i N).1.continuousOn
  exact (Complex.continuous_re.comp_continuousOn
    (c.comp Complex.continuous_ofReal.continuousOn m)).congr (by
      intro x hx
      simp only [Function.comp_apply, u.bare i N x hx, Complex.ofReal_re])

theorem shift_iff (u : Bare fam) (rate : CouplingRate u.disk) (h0 : 0 < C₁) :
    CouplingShift fam l K C₁ ↔
      ∀ i N, ∀ x ∈ Icc (fam.lo + C₁) fam.hi,
        (fam.tr (x-C₁)).β i (N+K) ≤ (fam.tr x).β (i+l*K) N ∧
        (fam.tr x).β (i+l*K) N ≤ (fam.tr x).β i (N+K) := by
  have sub (x) (hx : x ∈ Icc (fam.lo + C₁) fam.hi) : Icc (x-C₁) x ⊆ fam.I :=
    Icc_subset_Icc (by linarith [hx.1]) hx.2
  constructor
  · intro shift i N x hx
    obtain ⟨y, hy, e⟩ := shift i N x hx
    rw [e]
    have le := sub_le_self x h0.le
    have m := (bare_strict fam i (N+K)).monotoneOn
    exact ⟨m (sub x hx (left_mem_Icc.mpr le)) (sub x hx hy) hy.1,
      m (sub x hx hy) (sub x hx (right_mem_Icc.mpr le)) hy.2⟩
  intro h i N x hx
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (sub_le_self x h0.le)
    ((bare_continuous u rate i (N+K)).mono (sub x hx)) (h i N x hx)
  exact ⟨y, hy, e.symm⟩

theorem shift_unique (h : CouplingShift fam l K C₁) (i N : ℕ)
    {x : ℝ} (hx : x ∈ Icc (fam.lo + C₁) fam.hi) :
    ∃! y, y ∈ Icc (x-C₁) x ∧ (fam.tr x).β (i+l*K) N = (fam.tr y).β i (N+K) := by
  obtain ⟨y, hy, e⟩ := h i N x hx
  have sub : Icc (x-C₁) x ⊆ fam.I := Icc_subset_Icc (by linarith [hx.1]) hx.2
  exact ⟨y, ⟨hy, e⟩, fun z hz =>
    (bare_strict fam i (N+K)).injOn (sub hz.1) (sub hy) (hz.2.symm.trans e)⟩

#print axioms PhysicalSector.bare_strict
#print axioms PhysicalSector.bare_continuous
#print axioms PhysicalSector.shift_iff
#print axioms PhysicalSector.shift_unique
end PhysicalSector
