import Su2Joint.Haar

/-! The gauge supremum is taken on the full compact link space. Probability Haar conditioning has operator norm at most one. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I : Type} {P Q : Config n → Bra I} (s : Size I)

def uniform (P : Config n → Bra I) := ⨆ U, exterior s (P U)

theorem uniform_finite (h : Observable n I P) : BddAbove (Set.range (fun U => exterior s (P U))) := by
  induction h with
  | const p => exact ⟨exterior s p,by rintro _ ⟨_,rfl⟩; exact le_rfl⟩
  | @add P Q _ _ a b =>
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    refine ⟨x+y,?_⟩
    rintro _ ⟨U,rfl⟩
    exact (exterior_add _ _ _).trans (add_le_add (hx ⟨U,rfl⟩) (hy ⟨U,rfl⟩))
  | @mulScalar P f hf _ a =>
    obtain ⟨x,hx⟩ := a
    obtain ⟨_,M,hM,b⟩ := hf
    refine ⟨M*x,?_⟩
    rintro _ ⟨U,rfl⟩
    dsimp only
    rw [exterior_scale]
    exact mul_le_mul (b U) (hx ⟨U,rfl⟩) (nonnegative _ _) hM

theorem pointwise (h : Observable n I P) (U : Config n) : exterior s (P U) ≤ uniform s P :=
  le_ciSup (uniform_finite s h) U

theorem uniform_le {M : ℝ} (h : ∀ U, exterior s (P U) ≤ M) : uniform s P ≤ M := ciSup_le h

theorem uniform_nonneg (h : Observable n I P) : 0 ≤ uniform s P :=
  (nonnegative _ _).trans (pointwise s h 1)

theorem uniform_add (h : Observable n I P) (g : Observable n I Q) :
    uniform s (P+Q) ≤ uniform s P + uniform s Q :=
  uniform_le _ fun U => (exterior_add _ _ _).trans (add_le_add (pointwise s h U) (pointwise s g U))

theorem uniform_mul (h : Observable n I P) (g : Observable n I Q) :
    uniform s (P*Q) ≤ uniform s P * uniform s Q :=
  uniform_le _ fun U => (exterior_mul s (P U) (Q U)).trans
    (mul_le_mul (pointwise s h U) (pointwise s g U) (nonnegative _ _) (uniform_nonneg s h))

theorem uniform_scale (h : Observable n I P) (z : ℂ) :
    uniform s (z • P) = ‖z‖ * uniform s P := by
  by_cases hz : z = 0
  · simp [hz,uniform,exterior_zero]
  apply le_antisymm
  · apply uniform_le
    intro U
    rw [Pi.smul_apply,exterior_scale]
    exact mul_le_mul_of_nonneg_left (pointwise s h U) (norm_nonneg _)
  rw [← le_div_iff₀' (norm_pos_iff.mpr hz)]
  apply uniform_le
  intro U
  rw [le_div_iff₀' (norm_pos_iff.mpr hz),← exterior_scale]
  exact pointwise s (Observable.mulScalar (bounded_continuous continuous_const) h) U

theorem uniform_separates [Fintype I] (h : Observable n I P) :
    uniform s P = 0 ↔ P = 0 := by
  constructor
  · intro he
    funext U
    exact (exterior_separates s _).mp (le_antisymm ((pointwise s h U).trans_eq he) (nonnegative _ _))
  rintro rfl
  simp [uniform,exterior_zero]

theorem uniform_haar [Fintype I] {F : Config (n*3) → Bra I} (h : Observable (n*3) I F) :
    uniform s (integrate h) ≤ uniform s F :=
  uniform_le s (integrate_bound s h (pointwise s h))

end XuGap.Su2Construction.Joint
end
