import VacuumShare.Size
import VacuumShare.Invert

/-! Supply the unchanged clipped selection theorem. Auxiliary twist is algebraic at each cutoff. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

variable {X : Model}

theorem auxiliary (g : Frame X) (p : JointPoint X) (s : Scaled X) :
    RealData (sharePair X) := by
  obtain ⟨A,h⟩ := paired_high g p
  refine {
    R := g.R
    lo := g.lo
    hi := g.hi
    C₁ := g.C₁
    space := g.space
    kpos := g.kpos
    volume_one := g.volume_one
    volume_step := g.volume_step
    size := paired_size g
    point := ?_
    magnetic := ?_
    smooth := ?_
    real := ?_
    ratio := ?_
    twist := ?_
    rate := g.rate
    same := ?_
    shift := g.shift
    sign := sign_bound g s }
  · refine ⟨A,fun i N => ?_⟩
    obtain ⟨x,hx,_,b⟩ := h i N
    exact ⟨x,by rw [abs_of_nonneg (g.lo.trans hx.1)]; exact hx.2.trans g.hi,b⟩
  · intro i N x hx
    obtain ⟨a,b,c,d,e⟩ := g.real i N x hx
    rw [(real_sum i N g hx).1,(real_sum i N g hx).2]
    refine ⟨?_,mul_pos b (add_pos_of_pos_of_nonneg b d),?_,mul_nonneg b.le d,e⟩
    all_goals simp [sharePair,Complex.mul_im,a,c]
  · intro i N x hx
    obtain ⟨_,b,_,d,_⟩ := g.real i N x hx
    rw [balanced_ratio _ _ g hx,(real_sum i N g hx).1,(real_sum i N g hx).2]
    exact (scalar_ratio b d).1
  · intro i x hx ε he
    refine Eventually.of_forall fun N => ?_
    rw [(real_sum i N g hx).1,(real_sum i N g hx).2]
    nlinarith [sq_nonneg (X.F i N x).re]
  · refine ⟨A,fun i N => ?_⟩
    obtain ⟨x,hx,b,_⟩ := h i N
    exact ⟨x,hx,b⟩
  · intro i N x hx
    exact (damp_slope (g.smooth i N _ hx) (raw_nonneg i N g (Ioo_subset_Icc_self hx))).differentiableAt
  · intro i N
    exact congrArg (fun f => damp ∘ f) (g.same i N)

end VacuumShare

#print axioms VacuumShare.auxiliary
