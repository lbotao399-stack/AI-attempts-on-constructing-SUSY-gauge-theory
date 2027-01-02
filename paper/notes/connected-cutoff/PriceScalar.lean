import YM.CF.Taxi.Boot
import YM.CF.Vale.Sail

/-! A scalar regular germ contributes only to the empty fermion coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 24000

namespace Paper.Occupied
open YM YM.Lattice YM.CF YM.CF.Skye YM.CF.Scree YM.CF.Fock YM.CF.Pastry YM.CF.Tulip
open scoped Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
noncomputable section

def priceScalar (n : Side) : ℝ →L[ℝ] Cipher n :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Cipher n)

theorem priceScalar_hollow (n : Side) (r : ℝ) :
    priceScalar n r = Pastry.hollow (r : ℂ) := by
  apply Subtype.ext
  exact (Complex.coe_smul r (1 : FC (Dwell n))).symm

theorem priceScalar_crumb (n : Side) (r : ℝ) (s : Finset (Dwell n)) :
    crumb (priceScalar n r).val s = if s = ∅ then (r : ℂ) else 0 := by
  rw [priceScalar_hollow]
  change ((r : ℂ) • (1 : FC (Dwell n))) s ∅ = _
  by_cases hs : s = ∅ <;> simp [hs]

theorem priceScalar_paint (n : Side) (r : ℝ) (b d : Bool) (U : UNI (Single n)) :
    paintR b d U (priceScalar n r) = priceScalar n r := by
  change paintR b d U (r • (1 : Cipher n)) = r • (1 : Cipher n)
  rw [map_smul,map_one]

/-- The inclusion into ℂ preserves the direction estimates with constant one. -/
private theorem priceScalar_complex {n : Side} {a : RG.BudgetPoint} {o : Skye.Seat n}
    {f : tangD n → ℝ} {C : ℝ} (hf : Signs a o f C) :
    Signs a o (Complex.ofRealCLM ∘ f) C := by
  refine ⟨hf.grade,Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hf.paid,?_⟩
  intro j hj v hv
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf.paid (i := j) (Nat.cast_le.mpr hj)]
  exact (Complex.norm_real _).trans_le (hf.token j hj v hv)

/-- The constant from mixed directional derivatives is independent of the support,
the lattice size and the fermion weight. -/
theorem priceScalar_press (k : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (n : Side) (a : RG.BudgetPoint) (X : Scree.Hub n)
      (F : Pane n → ℝ) (C h : ℝ), a.order = k → a.Regular X.val.2 F →
      a.supBounds X.val.1 X.val.2 F C →
      PressB a X (fun V => priceScalar n (F V)) h (S*C) := by
  obtain ⟨S,hS,hjet⟩ := Taxi.takeF k
  refine ⟨S,hS,?_⟩
  intro n a X F C h hk hF hC
  have hcost := mul_nonneg hS hC.1
  have hsign (V : Pane n) (hV : pingS a.threshold X.val.2 V) :
      Signs a X.val.1 (F ∘ RG.increment V) (S*C) := by
    have healthy := ping_le hV
    have chart := hF.smooth V healthy
    refine ⟨hcost,chart,?_⟩
    intro j hj
    refine hjet j (hj.trans_eq hk) n a V F C X.val.1 hC.1 chart ?_ hj
    intro D hD
    refine hC.2 V healthy (List.replicate j D) (by simpa using hj) ?_
    intro y hy
    rw [(List.mem_replicate.mp hy).2]
    exact hD
  refine ⟨fun V W eq => congrArg (priceScalar n) (hF.sites V W eq),
    fun V => Flour.grainE.rsmul (F V),
    (priceScalar n).continuous.measurable.comp hF.borel,?_,
    fun V => Neutral.one.rsmul (F V),Pi.single ∅ (S*C),?_,?_,?_⟩
  · intro V g
    rw [hF.symmetry g V,priceScalar_paint]
  · intro s
    rw [Pi.single_apply]
    split_ifs
    · exact hcost
    · exact le_rfl
  · intro V hV s
    by_cases hs : s = ∅
    · subst s
      simp only [Pi.single_eq_same,priceScalar_crumb]
      exact priceScalar_complex (hsign V hV)
    · simp only [Pi.single_eq_of_ne hs,priceScalar_crumb,if_neg hs]
      exact Vale.sign_nil a X.val.1
  · exact le_of_eq (by simp [Pi.single_apply,Scree.tariff,Scree.endL,mul_ite])

end
end Paper.Occupied
