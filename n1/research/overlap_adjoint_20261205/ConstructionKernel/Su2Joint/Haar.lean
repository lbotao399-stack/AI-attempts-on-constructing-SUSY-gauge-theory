import Su2Joint.Dual
import Su2Block.Push

/-! Conditional integration of a bounded Borel exterior polynomial is defined by all coefficient readings, on every fiber with no exceptional set. -/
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

variable {I : Type} {P : Config (n*3) → Bra I}

theorem integrate_with (h : Observable (n*3) I P) {f : Config (n*3) → ℂ} (b : Bounded (n*3) f) :
    ∃ Q : Config n → Bra I, Observable n I Q ∧
      ∀ V (φ : Ket I), φ (Q V) = integrateFiber (fun U => f U * φ (P U)) V := by
  induction h generalizing f with
  | const p =>
    refine ⟨_,.mulScalar b.fiber (.const p),?_⟩
    intro V φ
    simp only [map_smul,smul_eq_mul,integrateFiber,integral_mul_const]
  | @add P Q hp hq a g =>
    obtain ⟨X,hx,ex⟩ := a b
    obtain ⟨Y,hy,ey⟩ := g b
    refine ⟨_,hx.add hy,fun V φ => ?_⟩
    have bp := b.mul (hp.read (fun _ => φ) (fun _ => bounded_continuous continuous_const))
    have bq := b.mul (hq.read (fun _ => φ) (fun _ => bounded_continuous continuous_const))
    simp only [map_add,mul_add,ex,ey,integrateFiber]
    exact (integral_add (bp.slice V) (bq.slice V)).symm
  | mulScalar hb _ a =>
    obtain ⟨X,hx,ex⟩ := a (b.mul hb)
    refine ⟨_,hx,fun V φ => ?_⟩
    simp only [ex,map_smul,smul_eq_mul,mul_assoc]

theorem integrated (h : Observable (n*3) I P) :
    ∃ Q : Config n → Bra I, Observable n I Q ∧
      ∀ V (φ : Ket I), φ (Q V) = integrateFiber (fun U => φ (P U)) V := by
  simpa only [one_mul] using integrate_with h (bounded_continuous (continuous_const (y:=(1:ℂ))))

def integrate (h : Observable (n*3) I P) := Classical.choose (integrated h)

theorem integrate_observable (h : Observable (n*3) I P) :
    Observable n I (integrate h) := (Classical.choose_spec (integrated h)).1

theorem integrate_apply (h : Observable (n*3) I P) (V : Config n) (φ : Ket I) :
    φ (integrate h V) = ∫ w, φ (P (rebuild V w)) ∂fiberHaar n :=
  (Classical.choose_spec (integrated h)).2 V φ

theorem integrate_bound [Fintype I] (s : Size I) (h : Observable (n*3) I P) {M : ℝ}
    (b : ∀ U, exterior s (P U) ≤ M) (V : Config n) : exterior s (integrate h V) ≤ M := by
  obtain ⟨φ,hφ,he⟩ := supporting s (integrate h V)
  rw [← he,integrate_apply]
  have hb := h.read (fun _ => φ) (fun _ => bounded_continuous continuous_const)
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (hb.slice V).norm (integrable_const M)
      (fun w => (hφ (P (rebuild V w))).trans (b _))).trans_eq (by simp))

end XuGap.Su2Construction.Joint
end
