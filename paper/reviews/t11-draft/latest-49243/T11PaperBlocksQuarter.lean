import Paper.Step06
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Proposed exact quarter symmetry on the NEW Paper.Theory doubled-fibre block functional
at PR #1639 head49243ccc9ccf1a8eff1eac5bb61312e8dfa7b951. This file is a draft
for target v4.32 replay; the actual microscopic physical/raw source conversion and
local RG effective coefficient normalization remain distinct. -/
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

lemma quarter_index_phase_new (k : ℤ) :
    Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ) * (4 * (k : ℂ))) = 1 := by
  rw [show I * ((Real.pi / 2 : ℝ) : ℂ) * (4 * (k : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- The actual spin-blind rectangular block average commutes with the site rotation.
Use `exp_lower` on a square block diagonal matrix and a strictly upper block to
avoid an unproved rectangular exponential lemma. -/
lemma blockGluino_siteRotation (U : GaugeField (N*3*2)) (α : ℝ) :
    (siteRotation (N:=N) α : FieldOp N) * blockGluino U =
      blockGluino U * (siteRotation (N:=N*3) α : FieldOp (N*3)) := by
  let A : FieldOp N := (I*α) • onSpin gammaFive
  let B : FieldOp (N*3) := (I*α) • onSpin gammaFive
  let M := blockGluino U
  let T : Matrix (Component N ⊕ Component (N*3)) (Component N ⊕ Component (N*3)) ℂ :=
    fromBlocks A 0 0 B
  let E : Matrix (Component N ⊕ Component (N*3)) (Component N ⊕ Component (N*3)) ℂ :=
    fromBlocks 0 M 0 0
  letI : CStarAlgebra (Matrix (Component N ⊕ Component (N*3)) (Component N ⊕ Component (N*3)) ℂ) := {}
  letI : NormedAlgebra ℚ (Matrix (Component N ⊕ Component (N*3)) (Component N ⊕ Component (N*3)) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hAB : A*M=M*B := by
    dsimp [A,B,M]
    rw [Matrix.smul_mul,Matrix.mul_smul,blockGluino_spin]
  have hc : Commute T E := by
    change T*E=E*T
    dsimp [T,E]
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp [hAB]
  have he : E * NormedSpace.exp T = NormedSpace.exp T * E := hc.symm.exp_right.eq
  obtain ⟨z,hz⟩ := exp_lower A (0 : Matrix (Component (N*3)) (Component N) ℂ) B
  have hz' : NormedSpace.exp T = fromBlocks (NormedSpace.exp A) 0 z (NormedSpace.exp B) := hz
  rw [hz'] at he
  dsimp [E] at he
  rw [fromBlocks_multiply,fromBlocks_multiply] at he
  have hp := congrArg (fun X : Matrix (Component N ⊕ Component (N*3)) (Component N ⊕ Component (N*3)) ℂ => X.toBlocks₁₂) he
  change (NormedSpace.exp A)*M=M*(NormedSpace.exp B)
  simpa using hp.symm

/-- The quarter-turn of an observable of the site-averaged gluino, with gauge fixed. -/
def quarterObservable (O : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : Grassmann N :=
  subst (siteRotation (N:=N) (Real.pi/2)) (O U)

/-- Exact symmetry of the complete (undivided) new Theory functional. -/
def Theory.QuarterInvariant (T : Theory N) : Prop := ∀ O, Tame O → T.value (quarterObservable O)=T.value O

lemma tame_quarter {O : GaugeField (N*2) → Grassmann N} (h : Tame O) : Tame (quarterObservable O) :=
  h.map (subst (siteRotation (N:=N) (Real.pi/2))).toLinearMap

/-- The actual new doubled-fibre original Theory is quarter invariant if its true weight
support has index divisible by four. No invertibility of D is required. -/
theorem original_quarter_invariant (cut : Lattice N) (w : Weight N)
    (hidx : ∀ U : GaugeField (N*2), w.density U ≠ 0 →
      ∃ k : ℤ, latticeIndex cut (fermionLinks U)=4*k) : (original cut w).QuarterInvariant := by
  intro O hO
  unfold Theory.value original
  dsimp only
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases h : w.density U=0
  · simp [h]
  · obtain ⟨k,hk⟩ := hidx U h
    simp only [LinearMap.smul_apply]
    unfold quarterObservable
    rw [fiber_rotation cut (fermionLinks U) (w.regular U h),hk,quarter_index_phase_new,one_mul]

/-- Apply the actual blocked index theorem to the actual weight's support bound. -/
theorem original_blocked_quarter : ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ),
    ∀ (M : ℕ+) (cut : Lattice (M*2*B)) (w : Weight (M*2*B)),
      (∀ U : GaugeField (M*2*B*2), w.density U ≠ 0 →
        ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ ε) →
      (original cut w).QuarterInvariant := by
  obtain ⟨B₀,h⟩ := index_multiple
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,hε,he⟩ := h B hB
  refine ⟨ε,hε,fun M cut w hw => original_quarter_invariant cut w ?_⟩
  intro U hU
  exact (he M cut U (hw U hU)).2

/-- Every actual defined deterministic block of this Theory preserves its quarter symmetry. -/
theorem block_quarter_invariant (T : Theory (N*3)) (h : T.QuarterInvariant) : T.block.QuarterInvariant := by
  intro O hO
  rw [block_value T (tame_quarter hO),block_value T hO,← h (blockObservable O) (tame_block hO)]
  congr 1
  funext U
  unfold blockObservable quarterObservable
  rw [subst_comp,subst_comp,blockGluino_siteRotation]

/-- Exact iteration on the actual Paper block operations. -/
theorem blocks_quarter_invariant : ∀ k (T : Theory (fine N k)), T.QuarterInvariant → (T.blocks k).QuarterInvariant
  | 0,_,h => h
  | k+1,T,h => blocks_quarter_invariant k T.block (block_quarter_invariant T h)

/-- Every quarter-odd observable of this functional vanishes, including after any actual block.
The identification of physical centered mass coefficients in the local RG action is separate. -/
theorem quarter_odd_vanish (T : Theory N) (h : T.QuarterInvariant)
    (O : GaugeField (N*2) → Grassmann N) (hO : Tame O)
    (ho : ∀ U, quarterObservable O U = - O U) : T.value O=0 := by
  have he := h O hO
  rw [funext ho] at he
  have hn : T.value (fun U => -O U) = -T.value O := by
    unfold Theory.value
    simp only [map_neg,integral_neg]
  rw [hn] at he
  exact CharZero.eq_neg_self_iff.mp he.symm

end
end Paper
