import SeaRows.Columns
import SeaRows.Heights

/-! Exact block norms on the dual row. Neither estimate divides by a positive singular height of the massless matrix. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

theorem adj_mass_norm {A : Op n} (c k : ℝ) (x : Vec n)
    (e : (cost m c:ℂ) • (A * star A * heightProjection U c) =
      (k:ℂ) • heightProjection U c) :
    cost m c * ‖act (star A) (act (heightProjection U c) x)‖^2 =
      k * ‖act (heightProjection U c) x‖^2 := by
  let y := act (heightProjection U c) x
  have q : (cost m c : ℂ) • act (A * star A) y = (k : ℂ) • y := by
    unfold y
    rw [← apply_mul,← apply_smul,e,apply_smul]
  have t := congrArg (fun z => ⟪y,z⟫_ℂ) q
  dsimp only at t
  rw [inner_smul_right,inner_smul_right,adj_square,inner_self_eq_norm_sq_to_K] at t
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow ‖act (heightProjection U c) x‖]
  exact t

include h in
theorem raw_norm (c : ℝ) (x : Vec n) :
    cost m c * ‖act (star (raw U m)) (act (heightProjection U c) x)‖^2 =
      ‖act (heightProjection U c) x‖^2 := by
  simpa only [one_mul] using adj_mass_norm (U:=U) (m:=m) (A:=raw U m) c 1 x
    (by rw [Complex.ofReal_one,one_smul,raw_height h])

include h in
theorem center_norm (c : ℝ) (x : Vec n) :
    cost m c * ‖act (star (center U m)) (act (heightProjection U c) x)‖^2 =
      (1-c^2) * ‖act (heightProjection U c) x‖^2 :=
  adj_mass_norm _ _ _ (center_height h c)

def BlockBound (U : Config n) (m : ℝ) (A : Op n) : Prop :=
  ∀ (c : ℝ) (x : Vec n),
    radius m c * ‖act (star A) (act (heightProjection U c) x)‖ ≤
      ‖act (heightProjection U c) x‖

include h in
theorem norm_to_bound {A : Op n}
    (e : ∀ c : ℝ, ∀ x : Vec n, cost m c * ‖act (star A) (act (heightProjection U c) x)‖^2 ≤
      ‖act (heightProjection U c) x‖^2) : BlockBound U m A := by
  intro c x
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,radius_sq h.2.1 h.2.2]
  exact e c x

include h in
theorem raw_bound : BlockBound U m (raw U m) :=
  norm_to_bound h (fun c x => (raw_norm h c x).le)

include h in
theorem center_bound : BlockBound U m (center U m) := by
  apply norm_to_bound h
  intro c x
  rw [center_norm h]
  exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

#print axioms XuGap.SeaRows.adj_mass_norm
#print axioms XuGap.SeaRows.raw_norm
#print axioms XuGap.SeaRows.center_norm
#print axioms XuGap.SeaRows.BlockBound
#print axioms XuGap.SeaRows.norm_to_bound
#print axioms XuGap.SeaRows.raw_bound
#print axioms XuGap.SeaRows.center_bound

end XuGap.SeaRows
