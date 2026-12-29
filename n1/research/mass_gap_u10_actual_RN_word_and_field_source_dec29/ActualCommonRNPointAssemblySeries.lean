import XuGap.PointForm
import XuGap.RowAssembly
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace XuGap
variable {H D:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup D] [Module ℂ D]
  (E:EnergyPieces D H) (m:ℕ) (C:ℝ) (hC:0≤C)
  (B:Momentum→ℕ→ℕ→H→L[ℂ]H)
  (hB:∀ x j k,‖B x j k‖≤ C*(1+(j:ℝ)+k)^m)

def actualPointAssemblyTerm (x:Momentum) (u v:D) (q:ℕ×ℕ):ℂ:=
  ⟪E.piece q.1 u,B x q.1 q.2 (E.piece q.2 v)⟫_ℂ

def actualPointAssemblyMajor (u v:D) (q:ℕ×ℕ):ℝ:=
  C*E.p (m+2) u*E.p (m+2) v *
    ((1/(1+(q.1:ℝ))^2)*(1/(1+(q.2:ℝ))^2))

theorem actualPointAssemblyMajor_summable (u v:D):
    Summable (actualPointAssemblyMajor E m C u v):=by
  exact ((square_weight_sum.mul_of_nonneg square_weight_sum (fun n=>by positivity) (fun n=>by positivity)).mul_left _)

include hC hB in
theorem actualPointAssemblyTerm_bound (x:Momentum) (u v:D) (q:ℕ×ℕ):
    ‖actualPointAssemblyTerm E B x u v q‖≤actualPointAssemblyMajor E m C u v q:=by
  let j:=q.1
  let k:=q.2
  have h : (1+(j:ℝ)+k)^m ≤ (1+(j:ℝ))^m*(1+(k:ℝ))^m := by
    rw [← mul_pow]
    have e : 0 ≤ (j:ℝ) * k := by positivity
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h1:(1+(j:ℝ))^m * ‖E.piece j u‖ ≤ E.p (m+2) u*(1/(1+(j:ℝ))^2):=by
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    have hh:=E.dom (m+2) j u
    rw [pow_add] at hh
    exact (by ring : (1+(j:ℝ))^m * ‖E.piece j u‖ * (1+(j:ℝ))^2 = (1+(j:ℝ))^m * (1+(j:ℝ))^2 * ‖E.piece j u‖).trans_le hh
  have h2:(1+(k:ℝ))^m * ‖E.piece k v‖ ≤ E.p (m+2) v*(1/(1+(k:ℝ))^2):=by
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    have hh:=E.dom (m+2) k v
    rw [pow_add] at hh
    exact (by ring : (1+(k:ℝ))^m * ‖E.piece k v‖ * (1+(k:ℝ))^2 = (1+(k:ℝ))^m * (1+(k:ℝ))^2 * ‖E.piece k v‖).trans_le hh
  change ‖⟪E.piece j u,B x j k (E.piece k v)⟫_ℂ‖≤_
  calc
    _≤C*((1+(j:ℝ))^m * ‖E.piece j u‖)*((1+(k:ℝ))^m * ‖E.piece k v‖):=by
      have hh:‖B x j k‖≤C*((1+(j:ℝ))^m*(1+(k:ℝ))^m):=(hB x j k).trans (mul_le_mul_of_nonneg_left h hC)
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((B x j k).le_of_opNorm_le hh _) (norm_nonneg _)).trans_eq ?_)
      ring
    _≤_:=by
      unfold actualPointAssemblyMajor
      have hh:=mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 (by positivity) (by positivity)
      exact hh.trans_eq (by dsimp [j,k];ring)

include hC hB in
theorem actualPointAssemblyTerm_summable (x:Momentum) (u v:D):
    Summable (actualPointAssemblyTerm E B x u v):=
  Summable.of_norm_bounded _ (actualPointAssemblyMajor_summable E m C u v)
    (actualPointAssemblyTerm_bound E m C hC B hB x u v)

#print axioms XuGap.actualPointAssemblyMajor_summable
#print axioms XuGap.actualPointAssemblyTerm_bound
#print axioms XuGap.actualPointAssemblyTerm_summable
end XuGap
