import B7FilledDepthIndexSource

/-! Direct use of the original absolute marked-order recurrence. No
Funded tree certificate or artificial ordered action is synthesized.
Source only, not compiled. -/

noncomputable section
open LatticeGap GoT Filter LatticeDag.BoundsSplit MeasureTheory
open scoped Classical

namespace XuGap.Filled

variable {S : Scale} {B : Data}

/-- Only the already existing Inputs replaces Sources in the finite
action certificate. The account and actual ordered coefficient are unchanged. -/
def ActionsInputs (P : Plan S B) (k cells n : ℕ) (z : ℂ) : Prop :=
  ∃ (ι E : Type) (_ : NormedAddCommGroup E)
    (D : ℕ → Sheet (Fin k)) (s : Finset ι)
    (x : ι → Entry (Fin k)) (v : Finset ι → ℂ),
    Inputs S P.O D n B.G B.C ∧ Nonempty (Account P D n cells s x) ∧
    OrderedActions E s x 1 (Real.exp (cells * B.u)) v ∧
    z = ∑ a ∈ s.powerset, v a

theorem Actions.inputs {P : Plan S B} {k cells n : ℕ} {z : ℂ}
    (h : Actions P k cells n z) : ActionsInputs P k cells n z := by
  obtain ⟨ι,E,inst,Z,D,s,x,v,h,ha,hv,he⟩ := h
  exact ⟨ι,E,inst,D,s,x,v,h.inputs,ha,hv,he⟩

theorem actions_inputs_read {P : Plan S B} {k cells n : ℕ} {z : ℂ}
    (h : z ∈ closure {u | ActionsInputs P k cells n u}) :
    Reading P k cells n 1 z := by
  apply closure_mono _ h
  rintro u ⟨ι,E,inst,D,s,x,v,h,ha,hv,rfl⟩
  exact ⟨ι,D,s,x,v,h,ha,hv.terms zero_le_one,rfl⟩

variable {tr : Trajectory} (D : Notes tr) (u : ℕ → ℕ → ℝ)

/-- Exact finite-reading closure: actual Inputs, Account and Terms
may be given directly, or via ActionsInputs. Physical cutoff N is
separate from literal integration depth n. -/
def LocalExpansionInputsAt {S : Scale} {B : Data} (P : Plan S B)
    (i H N n : ℕ) (w : Word) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (F : Ω → ℂ),
    IsProbabilityMeasure μ ∧ Integrable F μ ∧
    (Real.exp (-u i N) : ℂ) * wordInt D.R D.z i N w = (∫ y, F y ∂μ) ∧
    ∀ᵐ y ∂μ, Reading P w.length ((2*H)^4) n 1 (F y)

def CellInputsDepth : Prop :=
  ∃ depth : ℕ → ℕ, Tendsto depth atTop atTop ∧
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ),
    (∀ V ∈ 𝓥, V ∈ D.G) → 0 < m → 0 < δ →
    ∃ (r : ℕ) (S : Scale) (B : Data) (P : Plan S B), k ≤ B.k ∧
    ∀ᶠ i in atTop, ∀ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀) →
    ∀ᶠ N in atTop, ∀ w : Word,
      Filled 𝓥 k r δ (2 * m * D.a₀) δ (grid H) w →
        LocalExpansionInputsAt D u P i H N (depth N) w

theorem LocalExpansionAt.inputs {S : Scale} {B : Data} {P : Plan S B}
    {i H N n : ℕ} {w : Word}
    (h : LocalExpansionAt D u P i H N n w) :
    LocalExpansionInputsAt D u P i H N n w := by
  obtain ⟨Ω,m,μ,F,hμ,hf,he,hy⟩ := h
  exact ⟨Ω,m,μ,F,hμ,hf,he,hy.mono fun _ h => actions_read h⟩

theorem CellSourcesDepth.inputs (h : CellSourcesDepth D u) : CellInputsDepth D u := by
  obtain ⟨depth,hdepth,h⟩ := h
  refine ⟨depth,hdepth,?_⟩
  intro 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨r,S,B,P,hk,hp⟩ := h 𝓥 k m δ h𝓥 hm hδ
  refine ⟨r,S,B,P,hk,?_⟩
  filter_upwards [hp] with i hi H hH
  filter_upwards [hi H hH] with N hn w hw
  exact LocalExpansionAt.inputs D u (hn w hw)

theorem local_undivided_inputs_at {S : Scale} {B : Data} {P : Plan S B}
    {i H N n : ℕ} {w : Word}
    (ht : B.t ≤ n) (hk : w.length ≤ B.k * (2*H)^4)
    (h : LocalExpansionInputsAt D u P i H N n w) :
    ‖wordInt D.R D.z i N w‖ ≤ Real.exp (u i N) * P.base ^ (2*H)^4 := by
  obtain ⟨Ω,m,μ,F,hμ,_,he,hy⟩ := h
  haveI : IsProbabilityMeasure μ := hμ
  have hx := integrate_one ht hk hy
  rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hx
  rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hx

theorem cell_numerator_inputs_depth (h : CellInputsDepth D u) :
    FilledNumerator D u := by
  obtain ⟨depth,hdepth,h⟩ := h
  intro 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨r,S,B,P,hk,hp⟩ := h 𝓥 k m δ h𝓥 hm hδ
  refine ⟨P.base,r,?_⟩
  have ht : ∀ᶠ N in atTop, B.t ≤ depth N :=
    hdepth.eventually (eventually_ge_atTop B.t)
  filter_upwards [hp] with i hi H hH
  filter_upwards [hi H hH,ht] with N hn htn w hw
  have hc := (filled_count hw).trans (Nat.mul_le_mul_right _ hk)
  exact local_undivided_inputs_at D u htn hc (hn w hw)

theorem cell_bound_inputs_depth (hv : VacuumLower (tr := tr) u)
    (h : CellInputsDepth D u) : FilledCells D :=
  filledCells hv (cell_numerator_inputs_depth D u h)

#print axioms XuGap.Filled.ActionsInputs
#print axioms XuGap.Filled.Actions.inputs
#print axioms XuGap.Filled.actions_inputs_read
#print axioms XuGap.Filled.LocalExpansionInputsAt
#print axioms XuGap.Filled.CellInputsDepth
#print axioms XuGap.Filled.LocalExpansionAt.inputs
#print axioms XuGap.Filled.CellSourcesDepth.inputs
#print axioms XuGap.Filled.local_undivided_inputs_at
#print axioms XuGap.Filled.cell_numerator_inputs_depth
#print axioms XuGap.Filled.cell_bound_inputs_depth

end XuGap.Filled
