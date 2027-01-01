import TargetStressDecay.Undo

/-! Canonical compressed point operator from the original PointForm on the same Hilbert space. The choice of heat time cancels exactly. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H

def slice (F : ℝ → Op) (E : ℝ) :=
  back U 1 E zero_lt_one * F 1 * back U 1 E zero_lt_one

omit [CompleteSpace H] in
theorem heat_exchange {F : ℝ → Op} (h : Recon.PointForm U κ F)
    {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    Recon.heat U κ y * F x * Recon.heat U κ y =
      Recon.heat U κ x * F y * Recon.heat U κ x := by
  ext v
  exact (h.heat x y p q v).trans ((congrArg (fun t => F t v) (add_comm x y)).trans
    (h.heat y x q p v).symm)

theorem heated (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} (h : Recon.PointForm U κ F) {s E : ℝ} (p : 0 < s) (q : 0 < E) :
    Recon.heat U κ s * slice U F E * Recon.heat U κ s = band U E * F s * band U E := by
  let J := back U 1 E zero_lt_one
  let S := Recon.heat U κ
  have i := inverts U sp g zero_lt_one q
  have c : J * S s = S s * J := back_commutes U _ _ _ _
  calc
    _ = (S s * J) * F 1 * (J * S s) := by
      change S s * (J * F 1 * J) * S s = _
      simp only [mul_assoc]
    _ = (J * S s) * F 1 * (S s * J) := congrArg₂ (fun a b => a * F 1 * b) c.symm c
    _ = J * (S s * F 1 * S s) * J := by simp only [mul_assoc]
    _ = J * (S 1 * F s * S 1) * J := by rw [heat_exchange U h zero_lt_one p]
    _ = (J * S 1) * F s * (S 1 * J) := by simp only [mul_assoc]
    _ = _ := by rw [show J * S 1 = _ from i.last,show S 1 * J = _ from i.first]

theorem subwindow (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} (h : Recon.PointForm U κ F) {x y s : ℝ}
    (p : 0 < s) (q : 0 < x) (v : x ≤ y) :
    band U x * slice U F y * band U x = back U s x p * F s * back U s x p := by
  let J := back U s x p
  let S := Recon.heat U κ s
  have i := inverts U sp g p q
  have l : J * band U y = J := by
    exact (congrArg (fun t => t * band U y) i.down.symm).trans
      (by simp only [mul_assoc, (windows U).left x y q v];exact i.down)
  have r : band U y * J = J := by
    calc
      _ = band U y * (band U x * J) := by rw [show band U x * J = J from i.up]
      _ = _ := by rw [← mul_assoc,(windows U).right x y q v];exact i.up
  calc
    _ = (J * S) * slice U F y * (S * J) := by
      rw [show J * S = _ from i.last,show S * J = _ from i.first]
    _ = J * (S * slice U F y * S) * J := by simp only [mul_assoc]
    _ = J * (band U y * F s * band U y) * J := by rw [heated U sp g h p (q.trans_le v)]
    _ = (J * band U y) * F s * (band U y * J) := by simp only [mul_assoc]
    _ = _ := by rw [l,r]

theorem coherent (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} (h : Recon.PointForm U κ F) :
    Compress (band U) (slice U F) := by
  intro x y q v
  exact subwindow U sp g h zero_lt_one q v

end
end TargetStressDecay

#print axioms TargetStressDecay.slice
#print axioms TargetStressDecay.heat_exchange
#print axioms TargetStressDecay.heated
#print axioms TargetStressDecay.subwindow
#print axioms TargetStressDecay.coherent
