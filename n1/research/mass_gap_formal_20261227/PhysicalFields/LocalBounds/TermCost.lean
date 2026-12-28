import LocalBounds.Displace

/-!
# The energy derivative alone suffices on the retained shells

On 0 < s ≤ 1 the undifferentiated high-spin term already has a factor
s√s. Bound its derivative by e times the block norm. Split the error
linearly to use the existing radial estimate for the other summands.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace Compose
end Compose
open Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {e s A : ℝ} {F : Displace.Terms E H} {P : Products H}

def Compose.radialTerms (D : Displace.Terms E H) : Displace.Terms E H := {D with p := 0}

theorem Compose.error_decompose (D : Displace.Terms E H) (e : ℝ) :
    D.error e = (radialTerms D).error e + D.p D.Y := by
  change _ + D.p D.Y - D.W = D.q (D.Z + D.radial e) + (0:H) - D.W + D.p D.Y
  abel

theorem Compose.radial_inputs (he : e ∈ Ioc (0:ℝ) 1) (hs : 0 < s) (hA : 0 < A)
    (hm : P.Even s A) (hw : P.Odd s A) (read : P.Reads F e)
    (hz : ‖F.B F.Z‖ ≤ A * e^3 * √s) (hy : ‖F.B F.Y‖ ≤ A * (e^2 * √e) * (s * √s))
    (qz : ‖F.q F.Z‖ ≤ A * √e * ‖F.B F.Z‖)
    (qm : ∀ t ∈ Ioc 0 (Displace.stop e), ‖F.q (F.M t)‖ ≤ A * √e * ‖F.B (F.M t)‖)
    (integral : IntervalIntegrable F.M volume 0 (Displace.stop e)) :
    (radialTerms F).Inputs e s A := by
  have hp : ‖(0:H)‖ ≤ A * (e*s) * ‖F.B F.Y‖ := by
    rw [norm_zero]
    have := he.1
    positivity
  have bound : (radialTerms F).Costs e s A := ⟨hz,hy,qz,qm,hp⟩
  exact ⟨bound.boost he hm hw read,integral⟩

variable [CompleteSpace E] [CompleteSpace H]

theorem Compose.displace_estimate (he : e ∈ Ioc (0:ℝ) 1)
    (hs : s ∈ Ioc (0:ℝ) 1) (hA : 0 < A)
    (r : (radialTerms F).Inputs e s A) (der : ‖F.p F.Y‖ ≤ A * e * ‖F.B F.Y‖) :
    ‖F.error e‖ ≤ (4*A^2 + A) * Displace.scale e * √s := by
  have he0 := he.1
  have hs0 := hs.1
  have hY : ‖F.B F.Y‖ ≤ A * (e^2 * √e) * (s * √s) := r.oddY
  have h₁ := r.uniform he hs hA.le
  have h₂ : ‖F.p F.Y‖ ≤ A^2 * Displace.scale e * √s := by
    refine der.trans ((mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ A * e)).trans ?_)
    calc
      _ ≤ A * e * (A * (e^2 * √e) * (1 * √s)) := by
        have := hs.2
        gcongr
      _ = _ := by unfold Displace.scale; ring
  rw [error_decompose]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit [CompleteSpace E] [CompleteSpace H] in
theorem Compose.derivative_little {D : ℝ → Displace.Terms E H} (hA : 0 < A)
    (der : ∀ᶠ e in lo, ‖(D e).p (D e).Y‖ ≤ A * e * ‖(D e).B (D e).Y‖)
    (hy : (fun e => (D e).B (D e).Y) =o[lo] (fun e => e^2 * √e)) :
    (fun e => (D e).p (D e).Y) =o[lo] Displace.scale := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [self_mem_nhdsWithin,der,hy.bound (div_pos hc hA)] with e he h k
  change 0 < e at he
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ e^2 * √e)] at k
  rw [Displace.scale,Real.norm_of_nonneg (by positivity : 0 ≤ e^3 * √e)]
  exact h.trans ((mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ A * e)).trans_eq
    (by field_simp; ring))

theorem Compose.displace_little {D : ℝ → Displace.Terms E H} (hA : 0 < A)
    (h : ∀ᶠ e in lo, (radialTerms (D e)).Inputs e s A)
    (read : ∀ᶠ e in lo, P.Reads (D e) e)
    (der : ∀ᶠ e in lo, ‖(D e).p (D e).Y‖ ≤ A * e * ‖(D e).B (D e).Y‖)
    (hv : P.Vacuum)
    (hz : (fun e => (D e).B (D e).Z) =o[lo] (fun e => e^3))
    (hy : (fun e => (D e).B (D e).Y) =o[lo] (fun e => e^2 * √e)) :
    (fun e => (D e).error e) =o[lo] Displace.scale := by
  have h' : Strict (fun e => radialTerms (D e)) := ⟨hv.strict read,hz,hy⟩
  exact ((h'.remainder hA.le h).add (derivative_little hA der hy)).congr_left
    (fun e => (error_decompose (D e) e).symm)

#print axioms XuGap.Compose.error_decompose
#print axioms XuGap.Compose.radial_inputs
#print axioms XuGap.Compose.displace_estimate
#print axioms XuGap.Compose.derivative_little
#print axioms XuGap.Compose.displace_little
end XuGap
