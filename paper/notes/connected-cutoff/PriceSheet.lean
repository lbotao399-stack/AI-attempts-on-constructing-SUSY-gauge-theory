import PriceCorrection

/-! # Signed regular addresses for the matched Wilson exponent -/
set_option maxHeartbeats 650000
namespace Paper.Occupied
open Function YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start YM.WilsonStartup.Padded
open scoped ContDiff Classical
noncomputable section

variable {G : Gauge} {n : Side} {f : ℝ → ℝ}

/-- The action subtracts E. Each signed copy gets a negative share of
the log ratio. Dormant addresses carry zero. -/
def priceEntry (G : Gauge) (f : ℝ → ℝ) (c : ℝ) (i : Sheet n) : Config G n → ℝ :=
  i.elim (fun j => (-share) • priceCorrection G f c j.positive) (fun _ => 0)

/-- The regular part with the hard wall retained. Empty K means the
gas is supported on exactly those configurations with no flags. -/
def priceSheet (G : Gauge) (n : Side) (f : ℝ → ℝ) (c : ℝ) : Activities G n where
  reg i := eInfo (name (Sheet n) i)
  forced i := kInfo G (name (Foot n) i)
  E i := if fixed (Sheet n) i then priceEntry G f c (name (Sheet n) i) else 0
  K := 0

theorem priceEntry_null (G : Gauge) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) (c : ℝ) (p : WilsonStartup.Cell n) :
    ((-share) • priceCorrection G f c p) (1 : Config G n) = 0 ∧
    ∀ x y, logHessian ((-share) • priceCorrection G f c p) x y = 0 := by
  have hs : ContDiffAt ℝ 2 (priceCorrection G f c p ∘ increment 1) 0 :=
    ((priceFace_smooth hf p (1:Config G n)).contDiffAt.of_le (show (↑(2:ℕ∞) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).sub
      (((residual_smooth p (1:Config G n)).contDiffAt.of_le le_top).const_smul c)
  refine ⟨by simp [priceCorrection,priceFace,face_one,hf0,residual_one],fun x y => ?_⟩
  change iteratedFDeriv ℝ 2 ((-share) • (priceCorrection G f c p ∘ increment 1)) 0 ![x,y] = 0
  rw [iteratedFDeriv_const_smul_apply hs,priceCorrection_flat G hf hf0 hf1 p c 2 (by decide),
      smul_zero]
  rfl

theorem priceSheet_regular (G : Gauge) (n : Side) (hf : ContDiff ℝ ∞ f)
    (hf0 : f 0 = 0) (hf1 : _root_.deriv f 0 = 0) (c : ℝ) (a : BudgetPoint) :
    (priceSheet G n f c).RegularFamily a := by
  have h i : a.Regular (eInfo (name (Sheet n) i)).support ((priceSheet G n f c).E i) ∧
      (priceSheet G n f c).E i 1 = 0 ∧ ∀ x y, logHessian ((priceSheet G n f c).E i) x y = 0 := by
    simp only [priceSheet]; split
    · rcases name (Sheet n) i with p|q
      · refine ⟨times_reg (-share) ?_,priceEntry_null G hf hf0 hf1 c p.positive⟩
        change a.Regular p.skin (priceCorrection G f c p.positive)
        rw [Key.skin_positive]
        exact priceCorrection_regular G hf _ _ _
      exact ⟨zero_reg,rfl,fun x y => by simp [priceEntry,logHessian]⟩
    exact ⟨zero_reg,rfl,fun x y => by simp [logHessian]⟩
  exact ⟨fun i => (h i).1,fun i => (h i).2.1,fun i _ x y _ _ => (h i).2.2 x y⟩

theorem priceSheet_forced (G : Gauge) (n : Side) (f : ℝ → ℝ) (c : ℝ) (a : BudgetPoint) :
    (priceSheet G n f c).ForcedFamily a :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => Iff.rfl,fun _ => measurable_const,
   fun _ => MeasurableSet.univ,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
   fun _ _ h => (h rfl).elim⟩

theorem priceSheet_no_cost (G : Gauge) (n : Side) (f : ℝ → ℝ) (c : ℝ) (a : BudgetPoint) :
    (priceSheet G n f c).KBound a 0 := by
  refine ⟨fun _ => 0,fun i => ⟨le_rfl, fun U => (norm_zero : ‖(0:ℝ)‖ = 0).le⟩,fun x => ?_⟩
  simp [SumBudget,BudgetPoint.mass,summable_zero]

end
end Paper.Occupied
