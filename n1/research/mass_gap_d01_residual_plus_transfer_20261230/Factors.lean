import MassLift.Bulk

/-! Normalize using exactly the unweighted finite supremum of ManyFields. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

def gauge (r : ℕ) : Seminorm ℂ Test :=
  (Finset.range (r + 1)).sup (SchwartzMap.seminorm ℂ 0)

theorem gauge_le {n r : ℕ} (h : n ≤ r) (f : Test) :
    SchwartzMap.seminorm ℂ 0 n f ≤ gauge r f :=
  Finset.le_sup (f := SchwartzMap.seminorm ℂ 0) (Finset.mem_range.2 (Nat.lt_succ_of_le h)) f

theorem gauge_mono {n r : ℕ} (h : n ≤ r) (f : Test) : gauge n f ≤ gauge r f := by
  suffices gauge n ≤ gauge r from this f
  apply Finset.sup_le
  intro i hi g
  exact gauge_le ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans h) g

theorem gauge_zero (n : ℕ) (f : Test) (h : gauge n f = 0) : f = 0 := by
  ext x
  exact norm_le_zero_iff.mp
    ((SchwartzMap.norm_le_seminorm ℂ f x).trans ((gauge_le (Nat.zero_le n) f).trans h.le))

def normalizedTest (r : ℕ) (p : Mark) : Test :=
  ((gauge r p.2 : ℂ)⁻¹) • p.2

theorem normalized_sub (r : ℕ) (p : Mark) :
    tsupport (normalizedTest r p) ⊆ tsupport p.2 :=
  closure_mono fun x hx h => hx (by simp [normalizedTest,h])

theorem normalized_unit {r t : ℕ} (ht : t ≤ r) (p : Mark) :
    UnitTest t (normalizedTest r p) := by
  intro j hj
  unfold normalizedTest
  have hg : 0 ≤ gauge r p.2 := apply_nonneg _ _
  rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hg]
  rcases hg.eq_or_lt with h|h
  · simp [← h]
  · rw [inv_mul_le_one₀ h]
    exact gauge_le (hj.trans ht) _

theorem normalized_pay (E : Rates) (r : ℕ) (p : Mark) :
    ‖E p.1 p.2‖ = ‖E p.1 (normalizedTest r p)‖ * gauge r p.2 := by
  have he : (gauge r p.2 : ℂ) • normalizedTest r p = p.2 := by
    unfold normalizedTest
    by_cases h : gauge r p.2 = 0
    · rw [gauge_zero _ _ h, smul_zero, smul_zero]
    · rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),one_smul]
  have b := congrArg (fun f => ‖E p.1 f‖) he
  simpa [map_smul, norm_smul,Real.norm_of_nonneg (apply_nonneg (gauge r) p.2),
    mul_comm] using b.symm

def term (C ε : ℝ) (K r : ℕ) (p : Mark) : ℝ :=
  C / ε ^ K * gauge r p.2

theorem term_ge {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) (h1 : ε ≤ 1)
    (K r : ℕ) (p : Mark) : gauge r p.2 ≤ term C ε K r p := by
  have h : 1 ≤ C / ε ^ K :=
    (one_le_div (by positivity)).2 ((pow_le_one₀ hε.le h1).trans hC)
  exact le_mul_of_one_le_left (apply_nonneg _ _) h

theorem term_prod {C B ε : ℝ} (hε : 0 < ε) (hc : |C| ≤ B)
    {k r : ℕ} (hr : k ≤ r) (K : ℕ) (w : Word) :
    (w.map (term C ε K k)).prod ≤ (w.map (term B ε K r)).prod := by
  have h (p : Mark) : |term C ε K k p| ≤ term B ε K r p := by
    unfold term
    rw [abs_mul,abs_div,abs_of_pos (pow_pos hε K),abs_of_nonneg (apply_nonneg _ _)]
    exact mul_le_mul (div_le_div_of_nonneg_right hc (by positivity)) (gauge_mono hr _)
      (apply_nonneg _ _) (div_nonneg ((abs_nonneg _).trans hc) (by positivity))
  have a : |(w.map (term C ε K k)).prod| = (w.map (fun p => |term C ε K k p|)).prod := by
    induction w with
    | nil => simp
    | cons p w ih => simp [abs_mul, ih]
  exact (le_abs_self _).trans (a.le.trans (weights_mono _ _ w (fun _ _ => abs_nonneg _)
    (fun p _ => h p)))

#print axioms MassLift.gauge
#print axioms MassLift.gauge_le
#print axioms MassLift.gauge_mono
#print axioms MassLift.gauge_zero
#print axioms MassLift.normalizedTest
#print axioms MassLift.normalized_sub
#print axioms MassLift.normalized_unit
#print axioms MassLift.normalized_pay
#print axioms MassLift.term
#print axioms MassLift.term_ge
#print axioms MassLift.term_prod

end MassLift
end
