import AuxBoundary.FineBoundaryTopology

/-! Copy of `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineWilsonFactor.lean` by Renko6626 (commit `fd26954ee`);
the module names and the namespace (`Step18Aux.Boundary` there) are changed, and one space is added in `0 ≤ slabWeight` (Mathlib has a notation `≤s`). -/

/-! Exact splitting of the literal target's Wilson+cutoff product on the
actual fine links. All weights remain the original plaquette factors,
not pushdowns to a coarse or gauge-fixed law. -/
set_option autoImplicit false
noncomputable section
namespace AuxBoundary
open Paper Matrix Complex
open scoped BigOperators Topology ContDiff

def gaugeFactor (β : ℝ) (c : SU2 → ℝ) (g : SU2) : ℝ :=
  Real.exp (β/2 * (trace g.val).re) * c g

def faceWeight {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2))
    (p : FinePlaquette N) : ℝ :=
  if p.2.1 < p.2.2 then gaugeFactor β c (plaquette U p.1 p.2.1 p.2.2) else 1

def slabWeight {N : ℕ+} (axis : Fin 4) (s : Slab) (β : ℝ) (c : SU2 → ℝ)
    (U : GaugeField (N*2)) : ℝ :=
  ∏ p : FinePlaquette N, if faceTag axis p=s then faceWeight β c U p else 1

/-- Each gauge plaquette factor occurs exactly once. In particular boundary
plaquettes are not copied into both half weights. -/
theorem wilson_factor {N : ℕ+} (axis : Fin 4) (β : ℝ) (c : SU2 → ℝ)
    (U : GaugeField (N*2)) :
    wilsonWeight β c U=slabWeight axis .boundary β c U*
      slabWeight axis .plus β c U*slabWeight axis .minus β c U := by
  unfold wilsonWeight slabWeight
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  cases faceTag axis p <;> simp [faceWeight,gaugeFactor]

/-- A slab weight depends only on the actual links of the closed slab. Its
boundary weight depends only on the boundary links themselves. -/
theorem slabWeight_agree {N : ℕ+} (axis : Fin 4) (s : Slab) (β : ℝ) (c : SU2 → ℝ)
    (U V : GaugeField (N*2))
    (h : ∀ e,Allowed s (linkTag axis e) → U e=V e) :
    slabWeight axis s β c U=slabWeight axis s β c V := by
  unfold slabWeight
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : faceTag axis p=s
  · simp only [hp,if_true,faceWeight]
    by_cases hlt : p.2.1<p.2.2
    · rw [if_pos hlt,if_pos hlt,plaquette_agree axis s U V h p (ne_of_lt hlt) hp]
    · simp [hlt]
  · simp [hp]

theorem slabWeight_nonneg {N : ℕ+} (axis : Fin 4) (s : Slab) (β : ℝ) (c : SU2 → ℝ)
    (hc : ∀ g,0≤c g) (U : GaugeField (N*2)) : 0 ≤ slabWeight axis s β c U := by
  unfold slabWeight
  apply Finset.prod_nonneg
  intro p _
  split
  · unfold faceWeight
    split
    · exact mul_nonneg (Real.exp_pos _).le (hc _)
    · norm_num
  · norm_num

theorem cutoff_continuous {c : SU2→ℝ} (hc : IsCutoff c) : Continuous c := by
  obtain ⟨f,hf,he⟩ := hc.smooth
  rw [funext he]
  exact hf.continuous.comp (continuous_re.comp (Continuous.matrix_trace continuous_subtype_val))

theorem gaugeFactor_continuous (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c) :
    Continuous (gaugeFactor β c) := by
  unfold gaugeFactor
  apply Continuous.mul _ (cutoff_continuous hc)
  fun_prop

theorem slabWeight_continuous {N : ℕ+} (axis : Fin 4) (s : Slab) (β : ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) : Continuous (slabWeight (N:=N) axis s β c) := by
  unfold slabWeight
  apply continuous_finsetProd
  intro p _
  split
  · unfold faceWeight
    split
    · apply (gaugeFactor_continuous β hc).comp
      unfold plaquette
      fun_prop
    · exact continuous_const
  · exact continuous_const

/-- The actual cutoff and Wilson factor are invariant under inversion.
Only the real trace enters, not a gauge-dependent phase. -/
theorem gaugeFactor_inv (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c) (g : SU2) :
    gaugeFactor β c g⁻¹=gaugeFactor β c g := by
  obtain ⟨f,_,he⟩ := hc.smooth
  have ht : (trace (g⁻¹).val).re=(trace g.val).re := by
    change (trace (star g.val)).re=_
    rw [star_eq_conjTranspose,trace_conjTranspose]
    rfl
  simp only [gaugeFactor,he,ht]

theorem gaugeFactor_conj (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c) (g k : SU2) :
    gaugeFactor β c (k*g*k⁻¹)=gaugeFactor β c g := by
  obtain ⟨f,_,he⟩ := hc.smooth
  have ht : trace (k*g*k⁻¹).val=trace g.val := by
    change trace (k.val*g.val*(k⁻¹).val)=_
    have h : (k⁻¹).val*k.val=1 := congrArg Subtype.val (inv_mul_cancel k)
    rw [trace_mul_comm,← mul_assoc,h,one_mul]
  simp only [gaugeFactor,he,ht]

#print axioms wilson_factor
#print axioms slabWeight_agree
#print axioms slabWeight_nonneg
#print axioms slabWeight_continuous
#print axioms gaugeFactor_inv
#print axioms gaugeFactor_conj
end AuxBoundary
