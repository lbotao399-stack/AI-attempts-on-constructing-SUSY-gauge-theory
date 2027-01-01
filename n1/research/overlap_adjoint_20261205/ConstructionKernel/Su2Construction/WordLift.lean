import Su2Construction.AntiLift
import Su2Construction.TestProducts

/-! Tensors of ordered rows generate the entire exterior space additively.
A reversal is applied once to the whole word. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {I : Type} {k : ℕ}

theorem blade_head (f : Fin (k+1) → Test I) :
    blade f = gen (f 0) * blade (fun j : Fin k => f j.succ) :=
  ExteriorAlgebra.ιMulti_succ_apply f

theorem blade_end (f : Fin (k+1) → Test I) :
    blade f = blade (fun j : Fin k => f j.castSucc) * gen (f (Fin.last k)) := by
  simpa only [Fin.snoc_init_self] using blade_snoc (Fin.init f) (f (Fin.last k))

theorem lift_reverse_blade (T : Test I →ₛₗ[starRingEnd ℂ] Test I) (f : Fin k → Test I) :
    (liftReverse T).action (blade f) = blade (fun j => T (f j.rev)) := by
  induction k with
  | zero => rw [blade_nil,blade_nil,(liftReverse T).one]
  | succ k ih =>
    rw [blade_head,(liftReverse T).mul,(liftReverse T).letter,ih,blade_end (fun j => T (f j.rev))]
    simp only [Fin.rev_castSucc,Fin.rev_last]

theorem lift_blade (T : Test I →ₗ[ℂ] Test I) (f : Fin k → Test I) :
    ExteriorAlgebra.map T (blade f) = blade (fun j => T (f j)) := by
  induction k with
  | zero => rw [blade_nil,blade_nil,map_one]
  | succ k ih =>
    rw [blade_head,map_mul,ih,blade_head (fun j => T (f j)),gen,ExteriorAlgebra.map_apply_ι]
    rfl

theorem blade_span (p : Bra I) : ∀ D : Bra I → Prop,
    (∀ k (f : Fin k → Test I), D (blade f)) →
    (∀ (z : ℂ) x, D x → D (z • x)) → (∀ x y, D x → D y → D (x+y)) → D p := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap z =>
    intro D h hs _
    have ho := h 0 (fun _ => 0)
    rw [blade_nil] at ho
    simpa only [Algebra.smul_def,mul_one] using hs z 1 ho
  | ι x =>
    intro D h _ _
    simpa only [blade_head,blade_nil,mul_one,gen] using h 1 (fun _ => x)
  | add x y hx hy =>
    intro D h hs ha
    exact ha _ _ (hx D h hs ha) (hy D h hs ha)
  | mul x y hx hy =>
    intro D h hs ha
    refine hx (fun z => D (z*y)) (fun k f => ?_) ?_ ?_
    · refine hy (fun w => D (blade f*w)) (fun l g => ?_) ?_ ?_
      · change D (blade f * blade g)
        rw [← blade_append]; exact h _ _
      · intro z w hw
        rw [mul_smul_comm]; exact hs _ _ hw
      · intro u v hu hv
        rw [mul_add]; exact ha _ _ hu hv
    · intro z w hw
      rw [smul_mul_assoc]; exact hs _ _ hw
    · intro u v hu hv
      rw [add_mul]; exact ha _ _ hu hv

end XuGap.Su2Construction
end
