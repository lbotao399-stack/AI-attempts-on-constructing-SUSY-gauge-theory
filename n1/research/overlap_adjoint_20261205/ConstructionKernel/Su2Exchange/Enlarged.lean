import Su2Exchange.Combined

/-! The same enlarged ball covers every short determinant factor, including zero-weight hybrids. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable [Fintype E] [MeasurableSpace Y] {γ : Measure Y} {b : E → (I → Y) → ℝ} {c : ℝ}

omit [DecidableEq I] in
theorem field_transfer (he : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (h : Extension β m V s f) (z : Remaining n → SU2) (hc : GaugeChange γ b P β V c) :
    Transfer γ (withPfaffian b f z P) P β m V (c / pfChange f z) where
  scale := div_pos hc.scale (pfChange_pos f z)
  finite := by
    have hi := (joined_integral he hm hm' h z hc (fun _ => 1) continuous_const).1
    unfold present at hi
    simpa only [mul_one, RCLike.re_to_complex,Complex.ofReal_re] using hi.re
  change := joined_integral he hm hm' h z hc

def nearby (p : I → Site (n*3)) (J : ℕ) (i : I) :=
  univ.filter fun j => Network.length (p i) (p j) ≤ J

omit [DecidableEq I] in
theorem covers_small (p : I → Site (n*3)) {L : ℕ} (hl : 2*(N+J) ≤ L) :
    BallCover (expandedShell p J) (nearby p L) (longShells n N) := by
  intro e he i hi j hj
  have hk : e.2.val < N := by
    by_contra! h
    exact he (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,(Network.triangle (p i) e.1.1 (p j)).trans ?_⟩
  rw [Network.flip (p i)]
  omega

omit [DecidableEq I] [NeZero n] in
theorem near_size (hs : 0 ≤ s) (hp : multiplicity (n:=n) p s D) (J : ℕ) (i : I) :
    ∑ _j ∈ nearby p J i, (1:ℝ) ≤ Real.exp (s/4 * J)*D := by
  have h (j : I) (hj : j ∈ nearby p J i) :
      1 ≤ Real.exp (s/4 * J) * allowance s (p i) p j := by
    rw [allowance,← Real.exp_add,Real.one_le_exp_iff]
    have h' : (Network.length (p i) (p j) : ℝ) ≤ J := by exact_mod_cast (mem_filter.mp hj).2
    nlinarith
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (sum_le_univ_sum_of_nonneg (fun j => (Real.exp_pos _).le)).trans (hp (p i))

def badCost (s D : ℝ) (J : ℕ) :=
  (Real.exp (s/4 * J)*D)^2 * Real.exp (s/4 * (2*J))

theorem near_row (hs : 0 ≤ s) (hp : multiplicity (n:=n) p s D) (hD : 0 ≤ D) (J : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (i : I) :
    Row (nearby p J) (fun _ => q) (rho (n:=n) p) (2*(s/8)) i ≤ badCost s D J * q := by
  let U := Real.exp (s/4 * J)*D
  let A := Real.exp (s/4 * (2*J)) * q
  have hu : 0 ≤ U := by unfold U; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  have hmem (j) (hj : j ∈ univ.filter fun j => i ∈ nearby p J j) :
      j ∈ nearby p J i := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Network.flip]
    exact (mem_filter.mp (mem_filter.mp hj).2).2
  have hbound (j) (hj : j ∈ univ.filter fun j => i ∈ nearby p J j) (k)
      (hk : k ∈ (nearby p J j).erase i) : q * Real.exp (2*(s/8)*rho (n:=n) p i k) ≤ A := by
    have hl : rho (n:=n) p i k ≤ (2 * (J:ℝ)) := by
      unfold rho
      exact_mod_cast (Network.triangle _ (p j) _).trans
        ((Nat.add_le_add (mem_filter.mp (hmem j hj)).2
          (mem_filter.mp (mem_of_mem_erase hk)).2).trans (Nat.two_mul J).ge)
    unfold A
    rw [mul_comm q]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hq
  have hcard (j : I) (S : Finset I) (hj : S ⊆ nearby p J j) (b : ℝ) (hb : 0 ≤ b) :
      (∑ _k ∈ S, b) ≤ U*b := by
    have hl := (sum_le_sum_of_subset_of_nonneg hj
      (fun _ _ _ => (by norm_num : (0:ℝ) ≤ 1))).trans (near_size hs hp J j)
    simpa only [sum_mul,one_mul] using mul_le_mul_of_nonneg_right hl hb
  unfold Row
  apply le_trans _ (show (∑ _j ∈ univ.filter fun j => i ∈ nearby p J j, U*A) ≤ badCost s D J * q from
    (hcard i _ (fun _ hj => hmem _ hj) _ (mul_nonneg hu ha)).trans_eq (by unfold U A badCost; ring))
  exact sum_le_sum fun j hj => (sum_le_sum (hbound j hj)).trans
    (hcard j _ (erase_subset _ _) _ ha)

end XuGap.Su2Construction.Exchange
end
