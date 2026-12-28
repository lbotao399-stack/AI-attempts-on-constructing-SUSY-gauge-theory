import LocalBounds.WordBracket

/-!
Both directional descendants have the same energy order and cost
bound; the cut identity survives passage to the norm limits.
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

open Continuum (Point)
variable {z : Z} {W : ℕ → Ops D} {M : ℝ} {N : ℕ}


theorem Compose.bracket_bound (h : wholeBounds s W M N)
    {Q : Ops D} (eq : ∀ e : ℝ, 0 < e → ∃ R : Op H, ‖R‖ ≤ 2 * Real.sqrt e ∧
      ∀ i, cutAt s e (wordBracket Q W i) = R * cutAt s e (W i) - cutAt s e (W i) * R) :
    wholeBounds s (wordBracket Q W) (4*M) (N+1) := by
  have hm := h.1
  refine ⟨by positivity,?_⟩
  intro e he
  obtain ⟨R,hR,eq⟩ := eq e he
  obtain ⟨ha,hb⟩ := h.2 e he
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete ha
  have ht : Tendsto (fun i => cutAt s e (wordBracket Q W i)) atTop (𝓝 (R*L-L*R)) :=
    ((hL.const_mul R).sub (hL.mul_const R)).congr' (Eventually.of_forall fun i => (eq i).symm)
  refine ⟨ht.cauchySeq,?_⟩
  intro i
  have hs : Real.sqrt e ≤ 1+e := by
    nlinarith [Real.sq_sqrt he.le,sq_nonneg (Real.sqrt e - 1)]
  rw [eq]
  have hr := hR.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hr (hb i) (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul (hb i) hr (norm_nonneg _) (by positivity)))).trans_eq ?_)
  rw [pow_succ]
  ring

theorem Compose.ray_bounds (q : Charges g φ) (hz : det z (perp z) = 1)
    (h : wholeBounds s W M N) :
    wholeBounds s (wordBracket (rayOp q z) W) (4*M) (N+1) ∧
    wholeBounds s (wordBracket (rayOp q z).dagger W) (4*M) (N+1) := by
  let S := rayAlgebra q.physical hz
  constructor
  · exact bracket_bound h fun e he => ⟨_,(S.op_norm q.cut he.le 0).1,
      fun i => (ray_brackets q hz he (W i)).1⟩
  · exact bracket_bound h fun e he => ⟨_,(S.op_norm q.cut he.le 0).2,
      fun i => (ray_brackets q hz he (W i)).2⟩

def Compose.wordValue (s : Sector D) (W : ℕ → Ops D) (e : ℝ) :=
  limUnder atTop (fun i => cutAt s e (W i))

theorem Compose.ray_limits (q : Charges g φ) (hz : det z (perp z) = 1)
    (h : wholeBounds s W M N) (he : 0 < e) :
    let S := rayAlgebra q.physical hz
    let Q := rayOp q z
    let A := wordValue s W e
    wordValue s (wordBracket Q W) e = S.cutQ q.cut he.le 0 * A - A * S.cutQ q.cut he.le 0 ∧
    wordValue s (wordBracket Q.dagger W) e =
      S.cutBar q.cut he.le 0 * A - A * S.cutBar q.cut he.le 0 := by
  have ht : Tendsto (fun i => cutAt s e (W i)) atTop (𝓝 (wordValue s W e)) := by
    obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (h.2 e he).1
    rwa [wordValue,hL.limUnder_eq]
  let S := rayAlgebra q.physical hz
  have a (R : Op H) := (ht.const_mul R).sub (ht.mul_const R)
  exact ⟨((a (S.cutQ q.cut he.le 0)).congr' (Eventually.of_forall fun i =>
    (ray_brackets q hz he (W i)).1.symm)).limUnder_eq,
    ((a (S.cutBar q.cut he.le 0)).congr' (Eventually.of_forall fun i =>
    (ray_brackets q hz he (W i)).2.symm)).limUnder_eq⟩

#print axioms XuGap.Compose.bracket_bound
#print axioms XuGap.Compose.ray_bounds
#print axioms XuGap.Compose.ray_limits
end XuGap
