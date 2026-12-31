import SectorGap.Ordinary

/-!
# Twist, first boxes and the selected vacuum under a change of scalar

Every statement concerns a single CouplingFamily. All cutoff and period
maps are retained. The error factor for the twist depends on the fixed
period. No uniform cutoff in the period is needed.
-/

noncomputable section
open Set Filter LatticeGap LatticeDag LatticeDag.Energy
namespace SectorGap.Subtraction
open EnergyGrid

variable {fam : CouplingFamily} {S T : Disk fam}

theorem rescale (s t z : ℝ) :
    Real.exp (-t) * z = Real.exp (s-t) * (Real.exp (-s) * z) := by
  rw [← mul_assoc,← Real.exp_add,show s - t + -s = -t by ring]

theorem Close.twist (h : Close S T) (w : TwistBound S) : TwistBound T := by
  obtain ⟨C,hC⟩ := h
  intro i x hx ε he
  have p := Real.exp_pos (C * v S i)
  filter_upwards [w i x hx _ (div_pos he p)] with N t
  have ub := Real.exp_le_exp.mpr (abs_le.mp (hC x hx i N)).2
  rw [rescale (S.w x i N) (T.w x i N) (ZP fam x i N),
      rescale (S.w x i N) (T.w x i N) (ZA fam x i N)]
  apply le_trans (mul_le_mul_of_nonneg_left t (Real.exp_pos _).le)
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right ub (div_pos he p).le).trans_eq
    (mul_div_cancel₀ _ p.ne'))

theorem Close.small {k : ℕ} (h : Close S T) (w : LatticeOpen.SmallEach S k) :
    LatticeOpen.SmallEach T k := by
  obtain ⟨C,hC⟩ := h
  intro i hi x hx
  obtain ⟨b,hb,u⟩ := w i hi x hx
  refine ⟨Real.exp (-(C * v S i)) * b,mul_pos (Real.exp_pos _) hb,?_⟩
  filter_upwards [u] with N t
  rw [rescale (S.w x i N) (T.w x i N)]
  exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hC x hx i N)).1) t hb.le (Real.exp_pos _).le

/-- The selected ordinary vacuum lower bound for a fixed physical
trajectory, unchanged cutoff by cutoff except for the volume constant. -/
theorem lower_of_above {tr : Trajectory} {s t : ℕ → ℕ → ℝ} {C : ℝ}
    (cost : ∀ i N, t i N - s i N ≤ C * tr.side i ^ 4)
    (lower : BoundsSplit.VacuumLower (tr := tr) s) :
    BoundsSplit.VacuumLower (tr := tr) t := by
  obtain ⟨B,h⟩ := lower
  refine ⟨B + C,?_⟩
  filter_upwards [h] with i hi
  filter_upwards [hi] with N hN
  exact le_trans (Real.exp_le_exp.mpr (by linarith [cost i N])) hN

theorem Close.on_selection (h : Close S T) {x : ℝ} (hx : x ∈ fam.I)
    {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    BoundsSplit.VacuumLower (tr := (fam.tr x).sub p c hp hc)
        (fun i N => S.w x (p i) (c N)) →
    BoundsSplit.VacuumLower (tr := (fam.tr x).sub p c hp hc)
        (fun i N => T.w x (p i) (c N)) := by
  obtain ⟨C,t⟩ := h.symm
  apply lower_of_above (C := C)
  intro i N
  change T.w x (p i) (c N) - S.w x (p i) (c N) ≤ C * (fam.tr x).side (p i) ^ 4
  rw [fam.side_common x fam.lo]
  exact (abs_le.mp (t x hx (p i) (c N))).2

theorem Close.vacuum (h : Close S T) {x : ℝ} (hx : x ∈ fam.I)
    {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    BoundsSplit.VacuumLower (tr := (fam.tr x).sub p c hp hc)
        (fun i N => S.w x (p i) (c N)) ↔
    BoundsSplit.VacuumLower (tr := (fam.tr x).sub p c hp hc)
        (fun i N => T.w x (p i) (c N)) :=
  ⟨h.on_selection hx hp hc,h.symm.on_selection hx hp hc⟩

end SectorGap.Subtraction

#print axioms SectorGap.Subtraction.rescale
#print axioms SectorGap.Subtraction.Close.twist
#print axioms SectorGap.Subtraction.Close.small
#print axioms SectorGap.Subtraction.lower_of_above
#print axioms SectorGap.Subtraction.Close.on_selection
#print axioms SectorGap.Subtraction.Close.vacuum
