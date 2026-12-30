import Paper.Index

/-! # Exact identities for the finite functional -/
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

lemma haar_right (g : SU2) : MeasurePreserving (fun x => x*g) haar haar := by
  have c : Continuous fun x : SU2 => x*g := continuous_id.mul continuous_const
  haveI : IsProbabilityMeasure (haar.map fun x => x*g) := Measure.isProbabilityMeasure_map c.aemeasurable
  exact ⟨c.measurable,Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
/-- A gauge transformation preserves the measure. -/
lemma gauge_preserves {N : ℕ+} (t : Lattice N → SU2) :
    MeasurePreserving (gaugeTransform t) (gaugeMeasure N) (gaugeMeasure N) := by
  unfold gaugeMeasure gaugeTransform
  exact measurePreserving_pi (fun _ : Lattice N × Fin 4 => haar) (fun _ => haar) (f:=fun e u => t e.1*u*(t (e.1+unitStep e.2))⁻¹)
    fun e => (haar_right (t (e.1+unitStep e.2))⁻¹).comp (measurePreserving_mul_left haar (t e.1))
lemma gauge_inverse {N : ℕ+} (t : Lattice N → SU2) (U : GaugeField N) : gaugeTransform t⁻¹ (gaugeTransform t U)=U := by
  funext e; simp [gaugeTransform,mul_assoc]
lemma gauge_embedding {N : ℕ+} (t : Lattice N → SU2) : MeasurableEmbedding (gaugeTransform t) := by
  have c : ∀ s : Lattice N → SU2, Continuous (gaugeTransform s) := fun s => by unfold gaugeTransform; fun_prop
  have i : ∀ U, gaugeTransform t (gaugeTransform t⁻¹ U)=U := fun U => by
    have := gauge_inverse t⁻¹ U; rwa [inv_inv] at this
  exact (Homeomorph.mk ⟨gaugeTransform t,gaugeTransform t⁻¹,gauge_inverse t,i⟩ (c t) (c _)).measurableEmbedding
lemma links_gauge {N : ℕ+} (t : Lattice (N*2) → SU2) (U : GaugeField (N*2)) :
    fermionLinks (gaugeTransform t U)=gaugeTransform (t ∘ fineSite) (fermionLinks U) := by
  have s : ∀ (x : Lattice N) (i : Fin 4), fineSite x+unitStep i+unitStep i=fineSite (x+unitStep i) := by
    intro x i; rw [← node_is,← node_is]; exact (YM.CF.Cube.after x i).symm
  funext ⟨x,i⟩
  simp only [fermionLinks,gaugeTransform,Function.comp_apply,s]; group

/-- An example of a weight: a product over plaquettes that vanishes when a plaquette is far from one.
Any gauge invariant positive factor, such as the Wilson weight, can be added. -/
noncomputable def cutoffWeight (N : ℕ+) : Weight N where
  density U := ∏ p : Lattice N × Fin 4 × Fin 4, if p.2.1=p.2.2 then 1 else
    max 0 (1/60-‖adjoint (plaquette (fermionLinks U) p.1 p.2.1 p.2.2)-1‖)
  continuous := by
    refine continuous_finset_prod _ fun p _ => ?_
    split_ifs
    · exact continuous_const
    refine continuous_const.max (continuous_const.sub (continuous_norm.comp ((adjoint_continuous.comp ?_).sub continuous_const)))
    have := links_continuous (N:=N)
    unfold plaquette; fun_prop
  nonneg U := Finset.prod_nonneg fun p _ => by split_ifs; exacts [zero_le_one,le_max_left _ _]
  regular U h x i j hij := by
    have := (Finset.prod_ne_zero_iff.mp h) (x,i,j) (Finset.mem_univ _)
    simp only [hij,if_false] at this
    by_contra hn
    exact this (max_eq_left (by linarith [not_le.mp hn]))
  invariant t U := by simp only [links_gauge,plaquette_norm]
  free := by
    refine Finset.prod_pos fun p _ => ?_
    split_ifs
    · exact one_pos
    rw [links_trivial]
    simp [plaquette,trivialField,adjoint_one]

/-- (1) The finite functional is gauge invariant; the source rotates with the gluino.
(2) The chiral rotation `exp(iα γ₅(1-D))` acts on the massless functional exactly, for every source, and
multiplies the integrand by `exp(iαν)`, where `ν = Tr γ₅(1-D)` is the lattice index.
(3) On blocked lattices with small plaquettes `ν` is a multiple of four. The bound on the plaquettes depends
on the block size `B` and not on the volume `M`. -/
theorem finite_identities :
    (∀ {N : ℕ+} (w : Weight N) (cut : Lattice N) (t : Lattice (N*2) → SU2) m J F,
      functional w cut m J F =
        functional w cut m ((rotate (t ∘ fineSite))ᵀ * J * rotate (t ∘ fineSite)) (F ∘ gaugeTransform t)) ∧
    (∀ {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (α : ℝ) J, Regular U →
      gluinoIntegral cut U 0 ((chiralRotation cut U α)ᵀ * J * chiralRotation cut U α) =
        exp (I * α * latticeIndex cut U) * gluinoIntegral cut U 0 J) ∧
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (M : ℕ+) (cut : Lattice (M*2*B)) (U : GaugeField (M*2*B*2)),
      (∀ x i j, i ≠ j → ‖(plaquette U x i j).val - 1‖ ≤ ε) →
        Regular (fermionLinks U) ∧ ∃ k : ℤ, latticeIndex cut (fermionLinks U) = 4 * k := by
  refine ⟨fun {N} w cut t m J F => ?_,fun cut U α J h => chiral_identity cut U h α J,index_multiple⟩
  unfold functional
  rw [← (gauge_preserves t).integral_comp (gauge_embedding t)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only [Function.comp_apply]
  rw [w.invariant]
  by_cases h : w.density U=0
  · simp [h]
  rw [links_gauge,gluino_gauge cut _ _ (w.regular U h)]
end Paper
