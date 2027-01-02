import SeedAffected.Gram

/-! Numerical data still needed after the native positive reserve. The column of M controls bounded inputs. The fine and noise row bounds remain those of the native reserve. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualPhysicalRowsBuild851 ActualOwnerMismatchDefectPrice851
  ActualPhysicalCarryPrice851 ActualNativeReserveFromCarry851 SeedReserves
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d r L σ box : ℝ} {J : ℕ} {region : Finset C}
variable (R : Boxes X region box J) (N : Native X f W δ r)

structure Data where
  total : ℝ
  coarse : ℝ
  fine : ℝ
  noise : ℝ
  pos : 0 ≤ total
  cap : 0 ≤ coarse
  boxFine : 0 ≤ fine
  boxNoise : 0 ≤ noise
  boxes : 0 ≤ box
  input : ∀ j, ∑ p, |X.M p j| ≤ total
  output : ∀ j, ∑ p, |X.N p j| ≤ total
  complement : ∀ p, ∑ j, |X.N p j| ≤ total
  row : ∀ p i, ∑ q, |X.ellc (p,i) q| ≤ coarse
  col : ∀ q, ∑ p, |X.ellc p q| ≤ coarse
  fineEntry : ∀ q ∈ region, ∀ i, R.fine q i ≤ fine
  noiseEntry : ∀ q ∈ region, ∀ i, R.noise q i ≤ noise

variable (D : Data X R)

def price := 2*carryCap X N.Lcap

def shell := max 0 X.bc/3

def gramCost := 1 + D.total*max N.Bfine N.Bnoise + D.total*D.total

omit [Fintype B] [Fintype K] [NeZero m] in
theorem price_nonneg : 0 ≤ price X N :=
  mul_nonneg (by norm_num) (carryCapNonneg X _)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero n] [NeZero m] in
theorem shell_nonneg : 0 ≤ shell X := div_nonneg (le_max_left _ _) (by norm_num)

theorem gram_nonneg : 0 ≤ gramCost X R N D := by
  have ht := D.pos
  have hb := N.fine
  unfold gramCost
  positivity

theorem input_bounds : Bounds (fun i j => |X.M i j|) (max N.Bfine N.Bnoise) D.total := by
  refine ⟨N.fine.trans (le_max_left _ _),D.pos,fun _ _ => abs_nonneg _,?_,D.input⟩
  rintro (⟨p,i,j⟩|⟨p,i⟩)
  · exact (N.fineRows p i j).trans (le_max_left _ _)
  exact (N.noiseRows p i).trans (le_max_right _ _)

theorem output_bounds : Bounds (fun i j => |X.N i j|) D.total D.total :=
  ⟨D.pos,D.pos,fun _ _ => abs_nonneg _,D.complement,D.output⟩

theorem defect [DecidableEq C] (h : SeedAnnulus.Caps X L) (q : C) :
    |defectEnergy X.eval q| ≤ 3*(L*X.t)^2*gramCost X R N D :=
  defectPointAbs X.eval _ _ (mul_nonneg (zero_le_one.trans h.size) h.time.le)
    (gram_nonneg X R N D) (SeedAnnulus.carry_bound X h)
    (defect_row (input_bounds X R N D) (output_bounds X R D)) q

omit [Fintype B] [Fintype K] in
theorem carry_price (h : SeedAnnulus.Caps X L) (i : CC C) :
    |carry X.eval i| ≤ price X N*X.t := by
  have e := evalCarryAbs X h.primed N.Lcap N.path N.rows i
  exact e.trans ((mul_le_mul_of_nonneg_left N.fit (carryCapNonneg X _)).trans_eq
    (by unfold price; ring))

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.Data
#print axioms XuGap.SeedAffected.price
#print axioms XuGap.SeedAffected.shell
#print axioms XuGap.SeedAffected.gramCost
#print axioms XuGap.SeedAffected.price_nonneg
#print axioms XuGap.SeedAffected.shell_nonneg
#print axioms XuGap.SeedAffected.gram_nonneg
#print axioms XuGap.SeedAffected.input_bounds
#print axioms XuGap.SeedAffected.output_bounds
#print axioms XuGap.SeedAffected.defect
#print axioms XuGap.SeedAffected.carry_price
