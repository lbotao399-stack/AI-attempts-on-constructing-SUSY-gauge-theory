import LocalBounds.EvenColumn
import LocalBounds.ReciprocalStar
import LocalBounds.SiteFrame

/-!
A single reciprocal patch suffices for both columns. In the adjoint
column the two charges exchange places, and the minus sign in the
reflected reciprocal cancels reversal of the bracket.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {L : Finset Chart} {v : ℂ} {ρ j : ℝ} {R : Op H}
    {X Y : ℝ → Op H} {z : Z}


omit [CompleteSpace H] in
theorem Compose.even_congr {u w : ℝ → H} (h : Timelike.EvenRead SU2 j u)
    (eq : u =ᶠ[lo] w) : Timelike.EvenRead SU2 j w := by
  obtain ⟨n,x,hx,k⟩ := h
  exact ⟨n,x,hx,eq.symm.trans k⟩

theorem Compose.adjoint_brackets {A B C Q W : Op H}
    (adj : star Q = W) (h : B = Q * A - A * Q ∧ C = W * A - A * W) :
    star C = Q * (-star A) - (-star A) * Q ∧
    star B = W * (-star A) - (-star A) * W := by
  have rev : star W = Q := by rw [← adj,star_star]
  rw [h.1,h.2,star_sub,star_sub,star_mul,star_mul,star_mul,star_mul,rev,adj]
  simp only [mul_neg,neg_mul,neg_sub_neg,and_self]

theorem Compose.even_columns (q : Charges g φ)
    (comm : ∀ e (he : 0 < e) i, Commute R (q.physical.cutQ q.cut he.le i) ∧
      Commute R (q.physical.cutBar q.cut he.le i))
    (hv : v ≠ 0) (p : Probe L) (hρ : 0 < ρ) (U : ℝ → Op H)
    (inner : ∀ᶠ e in lo, ∀ he : 0 < e,
      let S := rayAlgebra q.physical (companion p)
      let A := operatorTest m e (innerTest hv p ρ e) (U e)
      X e = S.cutQ q.cut he.le 0 * A - A * S.cutQ q.cut he.le 0 ∧
      Y e = S.cutBar q.cut he.le 0 * A - A * S.cutBar q.cut he.le 0)
    (hx : both R s.Ω (Timelike.OddRead SU2 (j+1/2)) X)
    (hy : both R s.Ω (Timelike.OddRead SU2 (j+1/2)) Y) :
    both R s.Ω (Timelike.EvenRead SU2 j)
      (fun e => operatorTest m e (inverseAt hv p ρ e) (U e)) := by
  refine ⟨even_column q (companion p) comm hρ (inverseAt hv p ρ) U
    (fun e => operatorTest m e (innerTest hv p ρ e) (U e))
    (inverse_support hv p ρ) (fun e he => direct_inverse m hv p hρ he (U e)) inner hx.1 hy.1,?_⟩
  refine even_congr (even_column (X := fun e => star (Y e)) (Y := fun e => star (X e))
    q (companion p) comm hρ (fun e => reflected (inverseAt hv p ρ e)) (fun e => star (U e))
    (fun e => -star (operatorTest m e (innerTest hv p ρ e) (U e)))
    (reflected_inverse_support hv p ρ) (fun e he => star_inverse g hv p hρ he (U e))
    ?_ hy.2 hx.2) ?_
  · filter_upwards [inner] with e h
    intro he
    exact adjoint_brackets ((rayAlgebra q.physical (companion p)).cut_adjoint q.cut he.le 0)
      (h he)
  · filter_upwards [self_mem_nhdsWithin] with e he
    rw [reflected_test g (show 0 < e from he)]

#print axioms XuGap.Compose.even_congr
#print axioms XuGap.Compose.adjoint_brackets
#print axioms XuGap.Compose.even_columns
end XuGap
