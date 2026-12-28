import LocalBounds.ActualPoint

/-!
# Coherence and monotonicity of errors on smaller energy cuts

Compress the entire product on both sides. The same holds at its norm
limit, and thus for the difference from any one approximant.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H


variable {f : ℝ} {X : ℝ → H →L[ℂ] H}

theorem Compose.cut_inside (s : Sector D) (he : 0 < e) (hef : e ≤ f) (A : Ops D) :
    s.P e * cutAt s f A * s.P e = cutAt s e A := by
  have hf := he.trans_le hef
  ext v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,cutAt,dif_pos hf,
    cutAt,dif_pos he]
  change s.P e (s.P f (A.act (s.cut.core hf.le (s.P e v)))) =
    s.P e (A.act (s.cut.core he.le v))
  rw [s.reverse_nest he.le hef,
    show s.cut.core hf.le (s.P e v) = s.cut.core he.le v from Subtype.ext (s.nest he.le hef v)]

theorem Compose.limit_inside
    (h : ∀ a, 0 < a → Tendsto (fun i => cutAt s a (W i)) atTop (𝓝 (X a)))
    (he : 0 < e) (hef : e ≤ f) : s.P e * X f * s.P e = X e := by
  refine tendsto_nhds_unique (((h f (he.trans_le hef)).const_mul (s.P e)).mul_const (s.P e)) ?_
  exact (h e he).congr' (Eventually.of_forall fun i => (cut_inside s he hef (W i)).symm)

theorem Compose.error_inside
    (h : ∀ a, 0 < a → Tendsto (fun i => cutAt s a (W i)) atTop (𝓝 (X a)))
    (he : 0 < e) (hef : e ≤ f) (A : Ops D) :
    ‖cutAt s e A - X e‖ ≤ ‖cutAt s f A - X f‖ := by
  have a := block_norm (s.P e) (cutAt s f A - X f) (s.P e)
    (s.cut.contract e he.le) (s.cut.contract e he.le)
  rwa [mul_sub,sub_mul,cut_inside s he hef,limit_inside h he hef] at a

#print axioms XuGap.Compose.cut_inside
#print axioms XuGap.Compose.limit_inside
#print axioms XuGap.Compose.error_inside
end XuGap
