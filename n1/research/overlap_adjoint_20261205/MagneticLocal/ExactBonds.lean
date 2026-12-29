import MeshColumn

/-!
# The exact forward densities on all grids of one history
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology MeasureTheory Matrix Module Submodule
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure Site Op)
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable (z : HistoryBonds t)

def HistoryBonds.chain (z : HistoryBonds t) {n : ℕ} (first : t.side 0 = n) :
    (l : ℕ) → l ≤ t.depth → Chain n (t.side l)
  | 0, _ => first ▸ Chain.stay (t.side 0)
  | l+1, hl => Chain.step (z.chain first l (Nat.le_of_succ_le hl)) (z.bond l hl)

def HistoryBonds.through (z : HistoryBonds t) {n m : ℕ} (first : t.side 0 = n)
    (side : t.side t.depth = m) : Chain n m :=
  side ▸ z.chain first t.depth le_rfl

omit [NeZero n] in
theorem HistoryBonds.start (first : t.side 0 = n) (f : Config n → ℝ) :
    (z.chain first 0 (Nat.zero_le _)).out f = changeGrid first f := by
  subst n
  rw [chain]
  change (Chain.stay (t.side 0)).out f = f
  rw [Chain.out]

omit [NeZero n] [NeZero m] in
theorem HistoryBonds.end_grid (first : t.side 0 = n) (side : t.side t.depth = m)
    (f : Config n → ℝ) :
    changeGrid side.symm ((z.chain first t.depth le_rfl).out f) =
      (z.through first side).out f := by
  subst m
  rfl

omit [NeZero n] [NeZero m] in
theorem chain_out_scale (Z : Chain n m) (f : Config n → ℝ) (x : ℝ) :
    Z.out (fun U => x * f U) = fun V => x * Z.out f V := by
  induction Z with
  | stay => simp only [Chain.out]
  | step _ w ih =>
    rw [Chain.out,Chain.out,ih]
    ext V
    unfold Bond.out
    simp_rw [mul_assoc,integral_const_mul]

def HistoryBonds.forward (z : HistoryBonds t) (y : Column b) (first : t.side 0 = b.side) :
    StepDensities t where
  value l hl := (z.chain first l hl).out (fun U => Real.exp (-b.u) * y.density U)
  meas l hl := (chain_integral (z.chain first l hl) _ (measurable_const.mul (density_meas y))
    ((density_integrable y).const_mul _)).1
  int l hl := (chain_integral (z.chain first l hl) _ (measurable_const.mul (density_meas y))
    ((density_integrable y).const_mul _)).2.1

variable (y : Column b) (first : t.side 0 = b.side) (side : t.side t.depth = S.n)

theorem HistoryBonds.forward_start : (z.forward y first).starts y first :=
  z.start _ _

theorem HistoryBonds.forward_end :
    (z.forward y first).lastValue side = atTerminal (z.through first side) y := by
  unfold StepDensities.lastValue
  simp only [forward]
  rw [z.end_grid first side,chain_out_scale]
  rfl

theorem HistoryBonds.forward_step (l : ℕ) (hl : l < t.depth) :
    (z.forward y first).value (l+1) hl =
      (z.bond l hl).out ((z.forward y first).value l hl.le) := by
  simp only [forward,chain,Chain.out]

theorem HistoryBonds.forward_loss (P : PatchTest (t.side t.depth)) :
    z.loss P (z.forward y first) = 0 := by
  refine Finset.sum_eq_zero ?_
  intro l hl
  have h := Finset.mem_range.mp hl
  rw [defect,dif_pos h,z.forward_step y first l h]
  simp [PatchTest.read]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.HistoryBonds.start
#print axioms XuGap.MagneticGrid.HistoryBonds.end_grid
#print axioms XuGap.MagneticGrid.chain_out_scale
#print axioms XuGap.MagneticGrid.HistoryBonds.forward_start
#print axioms XuGap.MagneticGrid.HistoryBonds.forward_end
#print axioms XuGap.MagneticGrid.HistoryBonds.forward_step
#print axioms XuGap.MagneticGrid.HistoryBonds.forward_loss
