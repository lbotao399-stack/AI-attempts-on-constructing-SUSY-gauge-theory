import MovingTuple

/-! Measurability of each original massive line with both physical flags.
The cut is still a whole eigenspace of the massless operator. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

open scoped Matrix.L2OpNorm
variable {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Config n)

omit [NeZero n] in
theorem measurable_inverse (A : Ω → Op n) (hA : Measurable A) :
    Measurable (fun ω => (A ω)⁻¹) := by
  have hc : Continuous (fun x : Op n => x) := continuous_id
  have hd : Measurable (fun ω => (A ω).det) := hc.matrix_det.measurable.comp hA
  have ha : Measurable (fun ω => (A ω).adjugate) := hc.matrix_adjugate.measurable.comp hA
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact hd.inv.smul ha

theorem measurable_pair {ι : Type*} [Fintype ι] [MeasurableSpace (Matrix ι ι ℂ)]
    [BorelSpace (Matrix ι ι ℂ)] (P R : Ω → Matrix ι ι ℂ) (v u : Ω → ι → ℂ)
    (hp : Measurable P) (hr : Measurable R) (hv : Measurable v) (hu : Measurable u) :
    Measurable (fun ω => ((v ω ᵥ* P ω) ᵥ* R ω) ⬝ᵥ u ω) := by
  have hc : Continuous (fun x : (ι → ℂ) × Matrix ι ι ℂ => x.1 ᵥ* x.2) :=
    continuous_fst.matrix_vecMul continuous_snd
  have hq : Measurable (fun ω => v ω ᵥ* P ω) := hc.measurable.comp (hv.prodMk hp)
  have hz : Measurable (fun ω => (v ω ᵥ* P ω) ᵥ* R ω) := hc.measurable.comp (hq.prodMk hr)
  unfold dotProduct
  exact Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp hz).mul
    ((measurable_pi_apply i).comp hu))

theorem measurable_line (hd : Measurable (fun ω => overlap (g ω)))
    (m : ℝ) (c : Ω → ℝ) (hc : Measurable c) (k : Ω → Bool × Bool)
    (hk : MeasurableSet {ω | (k ω).1 = true} ∧ MeasurableSet {ω | (k ω).2 = true})
    (v u : Ω → Slot n → ℂ) (hv : Measurable v) (hu : Measurable u) :
    Measurable (fun ω => readBin (g ω) m (c ω) (k ω) (v ω) (u ω)) := by
  have hp := measurable_projection g hd c hc
  have hm : Measurable (fun ω => massive (g ω) m) :=
    measurable_const.add (measurable_const.smul hd)
  have hr := measurable_inverse _ hm
  have hb : Measurable (fun ω => binPair (g ω) m (c ω) (v ω) (u ω)) :=
    measurable_pair _ _ _ _ hp (hr.mul measurable_const) hv hu
  have ha : Measurable (fun ω => unitBin (g ω) (c ω) (v ω) (u ω)) :=
    measurable_pair _ _ _ _ hp measurable_const hv hu
  exact Measurable.ite hk.1 (Measurable.ite hk.2 hb (hb.sub ha))
    (Measurable.ite hk.2 ha measurable_const)

#print axioms XuGap.MovingObserver.measurable_inverse
#print axioms XuGap.MovingObserver.measurable_pair
#print axioms XuGap.MovingObserver.measurable_line

end XuGap.MovingObserver
