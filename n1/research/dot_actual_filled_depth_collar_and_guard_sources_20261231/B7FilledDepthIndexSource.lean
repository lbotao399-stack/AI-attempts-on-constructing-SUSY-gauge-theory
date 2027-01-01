import XuGap.FilledLeaf

/-! Separate the outer physical cutoff index from the actual number of
integration levels. The physical numerator, scalar, word and final
estimate are unchanged. Source-only candidate; not compiled. -/

noncomputable section
open LatticeGap GoT Filter LatticeDag.BoundsSplit MeasureTheory

namespace XuGap.Filled

variable {tr : Trajectory} (D : Notes tr) (u : ℕ → ℕ → ℝ)

/-- N indexes the actual physical regulator in D, n the actual number
of auxiliary RG levels used to evaluate that same regulator. -/
def LocalExpansionAt {S : Scale} {B : Data} (P : Plan S B)
    (i H N n : ℕ) (w : Word) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (F : Ω → ℂ),
    IsProbabilityMeasure μ ∧ Integrable F μ ∧
    (Real.exp (-u i N) : ℂ) * wordInt D.R D.z i N w = (∫ y, F y ∂μ) ∧
    ∀ᵐ y ∂μ, F y ∈ closure {v | Actions P w.length ((2*H)^4) n v}

/-- The integration depth is common to all words, periods and roster
estimates, and tends to infinity along the given physical subsequence. -/
def CellSourcesDepth : Prop :=
  ∃ depth : ℕ → ℕ, Tendsto depth atTop atTop ∧
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ),
    (∀ V ∈ 𝓥, V ∈ D.G) → 0 < m → 0 < δ →
    ∃ (r : ℕ) (S : Scale) (B : Data) (P : Plan S B), k ≤ B.k ∧
    ∀ᶠ i in atTop, ∀ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀) →
    ∀ᶠ N in atTop, ∀ w : Word,
      Filled 𝓥 k r δ (2 * m * D.a₀) δ (grid H) w →
        LocalExpansionAt D u P i H N (depth N) w

theorem CellSources.depth (h : CellSources D u) : CellSourcesDepth D u := by
  refine ⟨id, tendsto_id, ?_⟩
  intro 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨r,S,B,P,hk,hp⟩ := h 𝓥 k m δ h𝓥 hm hδ
  refine ⟨r,S,B,P,hk,?_⟩
  filter_upwards [hp] with i hi H hH
  filter_upwards [hi H hH] with N hn w hw
  exact hn w hw

theorem local_undivided_at {S : Scale} {B : Data} {P : Plan S B}
    {i H N n : ℕ} {w : Word}
    (ht : B.t ≤ n) (hk : w.length ≤ B.k * (2*H)^4)
    (h : LocalExpansionAt D u P i H N n w) :
    ‖wordInt D.R D.z i N w‖ ≤ Real.exp (u i N) * P.base ^ (2*H)^4 := by
  obtain ⟨Ω,m,μ,F,hμ,_,he,hy⟩ := h
  haveI : IsProbabilityMeasure μ := hμ
  have hr : ∀ᵐ y ∂μ, Reading P w.length ((2*H)^4) n 1 (F y) :=
    hy.mono fun _ h => actions_read h
  have hx := integrate_one ht hk hr
  rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hx
  rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hx

theorem cell_numerator_depth (h : CellSourcesDepth D u) : FilledNumerator D u := by
  obtain ⟨depth,hdepth,h⟩ := h
  intro 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨r,S,B,P,hk,hp⟩ := h 𝓥 k m δ h𝓥 hm hδ
  refine ⟨P.base,r,?_⟩
  have ht : ∀ᶠ N in atTop, B.t ≤ depth N :=
    hdepth.eventually (eventually_ge_atTop B.t)
  filter_upwards [hp] with i hi H hH
  filter_upwards [hi H hH,ht] with N hn htn w hw
  have hc := (filled_count hw).trans (Nat.mul_le_mul_right _ hk)
  exact local_undivided_at D u htn hc (hn w hw)

theorem cell_bound_depth (hv : VacuumLower (tr := tr) u)
    (h : CellSourcesDepth D u) : FilledCells D :=
  filledCells hv (cell_numerator_depth D u h)

#print axioms XuGap.Filled.LocalExpansionAt
#print axioms XuGap.Filled.CellSourcesDepth
#print axioms XuGap.Filled.CellSources.depth
#print axioms XuGap.Filled.local_undivided_at
#print axioms XuGap.Filled.cell_numerator_depth
#print axioms XuGap.Filled.cell_bound_depth

end XuGap.Filled
