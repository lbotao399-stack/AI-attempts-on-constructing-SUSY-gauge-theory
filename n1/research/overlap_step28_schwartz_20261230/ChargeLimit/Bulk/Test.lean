import ChargeLimit.Bulk.Insertions
import ChargeLimit.MinorStrong

/-! A single restriction of the gauge integral works at every order and for all joint Schwartz tests. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}

def reading (H : Estimates c) (N : ℕ+) (a β q : ℝ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * f (Cubes.sample a x) * kept H β q (letters Z l x)

theorem joint (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (ha : 0 < a) (ha' : a ≤ 1) (q : ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    {f : 𝓢(Points k,ℂ)} (hf : Controls (degree k) 0 f K) (N : ℕ+) :
    ‖latticeCorrelation (N:=N) a β c Z l f - reading H N a β q Z l f‖ ≤
      (3^degree k * K * (Real.exp (-q) * Minor.total Z l)) * mass k := by
  have ht := Minor.step_bound ha ha' hf
    (mul_nonneg (Real.exp_pos _).le (Minor.total_nonneg Z l)) (words (N:=N) H hc hb q Z l)
  simp only [Cubes.sum,← mul_assoc,mul_sub,Finset.sum_sub_distrib] at ht
  rw [mul_assoc (_ * K) _ (Minor.total Z l)] at ht
  exact ht

def restricted (H : Estimates L.c) (q : ℕ → ℝ) (l : Fin k → Paper.Field) (n : ℕ) :
    𝓢(Points k,ℂ) →L[ℂ] ℂ where
  toFun f := reading H (L.N n) (L.a n) (L.β n) (q n) (L.Z n) l f
  map_add' f g := by
    simp only [reading,add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [reading,smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  cont := by
    unfold reading
    apply continuous_finsetSum
    intro x _
    exact (continuous_const.mul (evaluateAt _).continuous).mul continuous_const

end ChargeLimit.Bulk
