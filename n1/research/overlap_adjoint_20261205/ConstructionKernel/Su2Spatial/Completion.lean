import Su2Spatial.FiniteRange

/-! Approximation is in the normalized projective source norm itself. No norm on a single deterministic link field enters the definition. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

def controlledCells {J : Type} (L : Filter J) (s : J → FixedRegulator) (m : ℝ) : Prop :=
  ∀ ⦃b : ℕ⦄ ⦃P : BoxTest⦄, cellTest b P →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in L, testNorm (s j) m (P (s j)) ≤ M

structure uniformLimit {J : Type} (L : Filter J) (s : J → FixedRegulator)
    (m : ℝ) (P : BoxTest) : Prop where
  finite : ∀ r, finiteTest r m (P r)
  near : ∀ ε : ℝ, 0 < ε → ∃ (b : ℕ) (Q : BoxTest), cellTest b Q ∧
    ∀ᶠ j in L, testNorm (s j) m (P (s j) - Q (s j)) < ε

variable {J : Type} {L : Filter J} {s : J → FixedRegulator}

theorem cellTest.close (h : cellTest b P) : uniformLimit L s m P where
  finite r := h.spatial.finite r m
  near ε hε := ⟨b,P,h,.of_forall fun _ => by rw [sub_self,test_zero]; exact hε⟩

theorem uniformLimit.bound (h : uniformLimit L s m P) (hs : controlledCells L s m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in L, testNorm (s j) m (P (s j)) ≤ M := by
  obtain ⟨_,X,hX,hx⟩ := h.near 1 one_pos
  obtain ⟨M,hM,hm⟩ := hs hX
  refine ⟨1+M,by positivity,?_⟩
  filter_upwards [hx,hm] with j hj hj'
  have ha := test_triangle ((h.finite (s j)).sub (hX.spatial.finite (s j) m))
    (hX.spatial.finite (s j) m)
  rw [sub_add_cancel] at ha
  exact ha.trans (add_le_add hj.le hj')

theorem uniformLimit.add (h : uniformLimit L s m P) (g : uniformLimit L s m Q) :
    uniformLimit L s m (P+Q) := by
  refine ⟨fun r => (h.finite r).add (g.finite r),?_⟩
  intro ε hε
  obtain ⟨b,X,hX,hx⟩ := h.near _ (half_pos hε)
  obtain ⟨d,Y,hY,hy⟩ := g.near _ (half_pos hε)
  refine ⟨max b d,X+Y,(hX.mono (le_max_left _ _)).add (hY.mono (le_max_right _ _)),?_⟩
  filter_upwards [hx,hy] with j hi hj
  have ha := test_triangle ((h.finite (s j)).sub (hX.spatial.finite (s j) m))
    ((g.finite (s j)).sub (hY.spatial.finite (s j) m))
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact ha.trans_lt ((add_lt_add hi hj).trans_eq (add_halves ε))

theorem uniformLimit.smul (h : uniformLimit L s m P) (z : ℂ) :
    uniformLimit L s m (z • P) := by
  refine ⟨fun r => (h.finite r).smul z,?_⟩
  intro ε hε
  obtain ⟨b,X,hX,hx⟩ := h.near (ε/(‖z‖+1)) (by positivity)
  refine ⟨b,z • X,hX.smul z,?_⟩
  filter_upwards [hx] with j hj
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,test_smul ((h.finite _).sub (hX.spatial.finite _ _))]
  have he := (lt_div_iff₀ (by positivity : 0 < ‖z‖+1)).mp hj
  rw [mul_add,mul_one,mul_comm _ ‖z‖] at he
  exact lt_of_le_of_lt (le_add_of_nonneg_right (test_nonneg _ _ _)) he

end Thermal.Su2Construction
end
