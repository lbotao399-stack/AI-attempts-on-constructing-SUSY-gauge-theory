import XuGap.ActualStationaryScalarProjection948
import XuGap.ActualStationaryHistoryProvider948

/-! Original Stationary §4 scalar bound on the SAME finite history
as the two graph radii. Generated scalar B_I is computed only after
the completed G1/G2 bound, before extracting the ordinary moment.
This is the triangular scalar step, not an independent fitted I_s. -/
noncomputable section
namespace XuGap.ActualStationaryScalarRecurrence948
open XuGap.ActualStationaryHistoryProvider948

structure ScalarHistory {Hist:Type*} (R:OriginalHistory Hist) where
  BI : ℝ
  q : ℝ
  C0 : ℝ
  hBI : 0≤BI
  hq : 0≤q
  hC : 0≤C0
  hcontract : C0*q≤1/2
  I : Hist→ℕ→ℝ
  J : Hist→ℕ→ℝ
  u : Hist→ℕ→ℝ
  init : ∀ h,R.valid h→I h 0=0
  unprojected : ∀ h,R.valid h→∀ s,s<R.depth h→
    R.m1 h s≤2*R.B1→R.m1 h (s+1)≤2*R.B1→
    R.m2 h s≤2*R.B2→R.m2 h (s+1)≤2*R.B2→
    J h s≤BI+q*I h s
  projection : ∀ h,R.valid h→∀ s,s<R.depth h→
    I h (s+1)≤C0*J h s
  increment : ∀ h,R.valid h→∀ s,s<R.depth h→
    |u h s|≤2*J h s

theorem graph_radii {Hist:Type*} (R:OriginalHistory Hist) (h:Hist) (hv:R.valid h) :
    ∀ s≤R.depth h,R.m1 h s≤2*R.B1 ∧ R.m2 h s≤2*R.B2 := by
  intro s
  induction s with
  | zero =>
    intro _
    rw [R.init1 h hv,R.init2 h hv]
    constructor <;> linarith [R.hB1,R.hB2]
  | succ s ih =>
    intro hs
    obtain ⟨h1,h2⟩:=ih (by omega)
    have h1':R.m1 h (s+1)≤2*R.B1:=by linarith [R.step1 h hv s (by omega)]
    have h2':R.m2 h (s+1)≤2*R.B2:=by linarith [R.step2 h hv s (by omega) h1 h1']
    exact ⟨h1',h2'⟩

theorem unprojected_bound {Hist:Type*} {R:OriginalHistory Hist} (A:ScalarHistory R)
    (h:Hist) (hv:R.valid h) (s:ℕ) (hs:s<R.depth h)
    (hI:A.I h s≤2*A.C0*A.BI) :
    A.J h s≤2*A.BI := by
  obtain ⟨h1,h2⟩:=graph_radii R h hv s (by omega)
  obtain ⟨h1',h2'⟩:=graph_radii R h hv (s+1) (by omega)
  calc
    _≤A.BI+A.q*A.I h s:=A.unprojected h hv s hs h1 h1' h2 h2'
    _≤A.BI+A.q*(2*A.C0*A.BI):=add_le_add_left (mul_le_mul_of_nonneg_left hI A.hq) _
    _≤_:=by nlinarith [mul_nonneg (sub_nonneg.mpr A.hcontract) A.hBI]

theorem scalar_uniform {Hist:Type*} {R:OriginalHistory Hist} (A:ScalarHistory R)
    (h:Hist) (hv:R.valid h) :
    (∀ s≤R.depth h,A.I h s≤2*A.C0*A.BI) ∧
    ∀ s<R.depth h,A.J h s≤2*A.BI ∧ |A.u h s|≤4*A.BI := by
  have hI:∀ s≤R.depth h,A.I h s≤2*A.C0*A.BI := by
    intro s
    induction s with
    | zero =>intro _; rw [A.init h hv]; exact mul_nonneg (mul_nonneg (by norm_num) A.hC) A.hBI
    | succ s ih =>
      intro hs
      have hJ:=unprojected_bound A h hv s (by omega) (ih (by omega))
      calc
        _≤A.C0*A.J h s:=A.projection h hv s (by omega)
        _≤A.C0*(2*A.BI):=mul_le_mul_of_nonneg_left hJ A.hC
        _=_:=by ring
  refine ⟨hI,?_⟩
  intro s hs
  have hJ:=unprojected_bound A h hv s hs (hI s hs.le)
  exact ⟨hJ,by linarith [A.increment h hv s hs]⟩

end XuGap.ActualStationaryScalarRecurrence948
end
#print axioms XuGap.ActualStationaryScalarRecurrence948.graph_radii
#print axioms XuGap.ActualStationaryScalarRecurrence948.unprojected_bound
#print axioms XuGap.ActualStationaryScalarRecurrence948.scalar_uniform
