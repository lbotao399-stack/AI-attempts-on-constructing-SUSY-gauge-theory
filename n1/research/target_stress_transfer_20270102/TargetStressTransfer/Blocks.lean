import TargetStressTransfer.Separation

/-! The two operator orders have the same constant. The adjoint is taken after compression. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
theorem outer_step (sp : U.SpectrumIn forwardCone)
    {u v F : ℝ} (p : 0 < u) (q : u < v) (r : v ≤ F)
    {X : Op} (fin : band U F * X = X) :
    (v-u) * ‖(1 - band U v) * X * band U u‖ ≤
      ‖(1 - band U v) * changeBy (momentum U F 0) X * band U u‖ := by
  let A := momentum U F 0
  have move : A * (1 - band U v) = (1 - band U v) * A := by
    rw [mul_sub,sub_mul,mul_one,one_mul,show A * band U v = band U v * A from (band_momentum U _ _ _).symm]
  have eq : (1 - band U v) * changeBy A X * band U u =
      changeBy A ((1 - band U v) * X * band U u) := by
    unfold changeBy
    rw [mul_sub,sub_mul,← mul_assoc _ A X,← move]
    simp only [mul_assoc,show band U u * A = A * band U u from band_momentum U _ _ _]
  rw [eq]
  apply across U sp p q r
  · rw [mul_assoc, (windows U).left _ _ p le_rfl]
  · rw [← mul_assoc,← mul_assoc, mul_sub,mul_one,(windows U).left _ _ (p.trans q) le_rfl,
        sub_self,zero_mul,zero_mul]
  · have same : band U F * (1 - band U v) = (1 - band U v) * band U F := by
      rw [mul_sub,sub_mul,mul_one,one_mul,(windows U).left _ _ (p.trans q) r,
          (windows U).right _ _ (p.trans q) r]
    rw [← mul_assoc,← mul_assoc,same,mul_assoc _ (band U F) X,fin]

theorem inner_step (sp : U.SpectrumIn forwardCone)
    {u v F : ℝ} (p : 0 < u) (q : u < v) (r : v ≤ F)
    {X : Op} (fin : X * band U F = X) :
    (v-u) * ‖band U u * X * (1 - band U v)‖ ≤
      ‖band U u * changeBy (momentum U F 0) X * (1 - band U v)‖ := by
  have a : band U F * star X = star X := by
    simpa only [star_mul,band_star] using congrArg star fin
  have b := outer_step U sp p q r a
  have expand : star (changeBy (momentum U F 0) X) = - changeBy (momentum U F 0) (star X) := by
    simp only [changeBy,star_sub,star_mul,momentum_star,neg_sub]
  rw [← norm_star (band U u * X * _), ← norm_star (band U u * changeBy _ X * _)]
  simp only [star_mul,star_sub,star_one,band_star,expand,neg_mul,mul_neg,norm_neg,
    ← mul_assoc]
  exact b

end
end TargetStressTransfer

#print axioms TargetStressTransfer.outer_step
#print axioms TargetStressTransfer.inner_step
