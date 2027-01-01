import ChargeLimit.JointLaw.Determinant
import ChargeLimit.PlaquetteRange

/-! Uniform bounds on every matrix entry and convergence of the quadratic form under entrywise limits. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Haar (Face)
open Matrix
open Plaquette (Mode chiralize canonical)
open Plaquettes (Path critical)
open scoped SchwartzMap
variable {R β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {L : Ordered.Regulators}
  {A B : Matrix Face Face ℝ} {p q : Face}

def normalized (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) := β • Plaquette.block N β c

lemma scaled_entries (H : Plaquettes.Thermal c R) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * Bulk.count N)
    (p q : Face) : |normalized N β c p q| ≤ H.hi := by
  have hd (r : Face) : 0 < β * Plaquette.block N β c r r ∧
      β * Plaquette.block N β c r r ≤ H.hi := by
    change 0 < β * Plaquette.gram N β c (0,r) (0,r) ∧ _ ≤ _
    unfold Plaquette.block
    rw [Matrix.submatrix_apply,Plaquette.gram_diag β hc]
    have hh := H.contact hc hn hb hl 0 r.property.ne
    exact ⟨H.low_pos.trans_le hh.1,hh.2⟩
  rw [normalized,Matrix.smul_apply,smul_eq_mul]
  by_cases he : p = q
  · subst p
    rw [abs_of_pos (hd q).1]
    exact (hd q).2
  have hs := Plaquette.strict β hc (p:=(0,p)) (q:=((0:Paper.Lattice N),q))
    (fun h => he (Prod.mk.inj h).2)
  change Plaquette.block N β c p q ^ 2 <
    Plaquette.block N β c p p * Plaquette.block N β c q q at hs
  apply le_of_sq_le_sq _ H.upper_pos.le
  rw [sq_abs,mul_pow]
  refine (mul_le_mul_of_nonneg_left hs.le (sq_nonneg β)).trans ?_
  rw [sq β,mul_mul_mul_comm,sq H.hi]
  exact mul_le_mul (hd p).2 (hd q).2 (hd q).1.le H.upper_pos.le

lemma form_limit {F : ℕ → Matrix Face Face ℝ} (hf : Tendsto F atTop (𝓝 A))
    (w : Face → ℝ) :
    Tendsto (fun r => w ⬝ᵥ (F r *ᵥ w)) atTop (𝓝 (w ⬝ᵥ (A *ᵥ w))) := by
  simp only [dotProduct,Matrix.mulVec]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun j _ => (Plaquette.entries.mp hf i j).mul_const _)

end ChargeLimit.JointLaw
