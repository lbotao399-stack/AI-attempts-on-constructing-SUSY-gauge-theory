import PressureDrift.Slope

/-! The unmodified one-push test leaves a positive displacement on the shorter strip. Keep the original charge for both top readings and both residuals. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem inside_shift {a p q u v κ x y b : ℝ} (hc : 0 < C)
    (e : TrialShift.budget a (a+4*C) C p q u v)
    (h : x ∈ Icc (a+C) (a+3*C+C/400)) (s : y ≤ x)
    (f : 399 * |b-(p-2*κ+(x-target a (a+4*C) C))| ≤ u + |x-target a (a+4*C) C|)
    (g : 399 * |b-(q-2*κ+(y-mid a (a+4*C)))| ≤ v + |y-mid a (a+4*C)|) :
    y ≤ x-C/400 := by
  by_contra! k
  obtain ⟨l,r⟩ := h
  have t : |x-target a (a+4*C) C| ≤ 3*C/2 := by
    unfold target mid
    rw [abs_le]
    constructor <;> linarith
  have w : |y-mid a (a+4*C)| ≤ C+C/400 := by
    unfold mid
    rw [abs_le]
    constructor <;> linarith
  have f' := le_abs_self (b-(p-2*κ+(x-target a (a+4*C) C)))
  have g' := neg_le_abs (b-(q-2*κ+(y-mid a (a+4*C))))
  unfold TrialShift.budget at e
  unfold target at *
  linarith [le_abs_self (p-q)]

theorem sample_lower {n m : ℕ} (a : TrialShift.Sample n) (b : TrialShift.Sample m)
    {z κ : ℝ} {f g : ℝ → ℝ} (p : a.reads κ z (z+4*C) f)
    (q : b.reads κ z (z+4*C) g) (hc : 0 < C) (e : a.test b z (z+4*C) C)
    {x : ℝ} (h : x ∈ Icc (z+C) (z+3*C+C/400)) :
    ∃ y ∈ Icc (x-C) (x-C/400), f x = g y := by
  have hx : x ∈ Icc (z+C) (z+4*C) := ⟨h.1,by linarith [h.2]⟩
  obtain ⟨y,hy,eq⟩ := a.compare b p q hc.le e hx
  have fx : x ∈ Icc z (z+4*C) := ⟨by linarith [hx.1],hx.2⟩
  have gy : y ∈ Icc z (z+4*C) := ⟨by linarith [hx.1,hy.1],hy.2.trans hx.2⟩
  have r := predict a.fit a.source a.match_on a.within_box κ (target z (z+4*C) C) x (p.1 x fx)
  have s := predict b.fit b.source b.match_on b.within_box κ (mid z (z+4*C)) y (q.1 y gy)
  rw [a.identify p fx,eq] at r
  rw [b.identify q gy] at s
  exact ⟨y,⟨hy.1,inside_shift hc e h hy.2 r s⟩,eq⟩

end PressureDrift

#print axioms PressureDrift.inside_shift
#print axioms PressureDrift.sample_lower
