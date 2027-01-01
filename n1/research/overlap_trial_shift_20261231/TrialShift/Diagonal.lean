import TrialShift.Keep

/-! A moving exceptional cutoff separates the order of the two eventual quantifiers. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift.Sparse

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

theorem keep_narrow (s : Narrow F l K C) : Narrow (family F K) l K C := by
  filter_upwards [s] with i r
  filter_upwards [r, eventually_gt_atTop ((i+1)*(l*K)+K),
    eventually_gt_atTop (i*(l*K)+K)] with N h a b
  intro x hx
  obtain ⟨y,hy,e⟩ := h x hx
  refine ⟨y,hy,?_⟩
  change (F.tr (reparam F K ((i+1)*(l*K)) N x)).β ((i+1)*(l*K)) N =
    (F.tr (reparam F K (i*(l*K)) (N+K) y)).β (i*(l*K)) (N+K)
  rw [reparam, if_neg a.ne', reparam, if_neg (by omega)]
  exact e

theorem keep (h : LocalFive S l K C) : LocalFive (disk S K) l K C :=
  ⟨bounded h.size K,twist h.twist K,point h.point K,keep_narrow h.shift,keep_sign h.sign K⟩

def TopEdge (F : CouplingFamily) (l K : ℕ) (C : ℝ) (i N : ℕ) : Prop :=
  ∃ y ∈ Icc (F.lo+3*C) (F.lo+4*C), (F.tr (F.lo+4*C)).β ((i+1)*(l*K)) N =
    (F.tr y).β (i*(l*K)) (N+K)

theorem exclusive (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (hd : 0 < l*K) (i : ℕ) (a : TopEdge F l K C i (i*(l*K))) :
    ¬ TopEdge (family F K) l K C i (i*(l*K)) := by
  obtain ⟨x,hx,h⟩ := a
  rintro ⟨y,hy,e⟩
  change y ∈ Icc (F.lo+3*C) (F.lo+4*C) at hy
  change (F.tr (reparam F K ((i+1)*(l*K)) (i*(l*K)) (F.lo+4*C))).β ((i+1)*(l*K)) (i*(l*K)) =
    (F.tr (reparam F K (i*(l*K)) (i*(l*K)+K) y)).β (i*(l*K)) (i*(l*K)+K) at e
  have p : i*(l*K) ≠ (i+1)*(l*K)+K := by rw [Nat.succ_mul]; omega
  rw [reparam, if_neg p,reparam, if_pos rfl,h] at e
  obtain ⟨c,hc',_,r⟩ := F.rate
  have t : F.lo + (y-F.lo)/4 < x := by linarith [hy.2,hx.1]
  have low := (r (i*(l*K)) (i*(l*K)+K) (F.lo + (y-F.lo)/4)
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ x
    ⟨by linarith [hx.1], hx.2.trans width⟩ t.le).1
  rw [e,sub_self] at low
  exact (not_le_of_gt (mul_pos hc' (sub_pos.mpr t))) low

end TrialShift.Sparse

#print axioms TrialShift.Sparse.keep_narrow
#print axioms TrialShift.Sparse.keep
#print axioms TrialShift.Sparse.exclusive
