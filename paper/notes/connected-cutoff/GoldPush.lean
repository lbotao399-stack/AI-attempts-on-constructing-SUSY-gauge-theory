import ForestChiral

/-! # Scalar propagation at arbitrary depth for the prescribed Gold kernel -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ)

theorem gold_kernel (j lag : ℕ) :
    (G.op lag (kint m B R.L j)).IsKernel (β (j+1)) SU.group := by
  apply RG.StepData.isKernel
  rw [G.patch_x]
  exact G.cloth

/-- The input coupling for the step ending at j is β(j+1).
For a push from k=i+d to i, start the lag at zero. The kernel at j
then has lag k-1-j as in Ladder.blockStep. -/
def goldPush (i : ℕ) : (d lag : ℕ) →
    (Orbit (cell m B R.L (i+d)) → ℂ) → Orbit (cell m B R.L i) → ℂ
  | 0, _, f => f
  | d+1, lag, f => goldPush i d (lag+1)
      (pushContraction (G.op lag (kint m B R.L (i+d))) (β (i+d+1)) f)

theorem goldPush_balance (i d lag : ℕ) {f : Orbit (cell m B R.L (i+d)) → ℂ}
    (hf : Integrable f (city _)) :
    Integrable (goldPush G m B β i d lag f) (city _) ∧
    (∫ s, goldPush G m B β i d lag f s ∂city _) = ∫ u, f u ∂city _ := by
  induction d generalizing lag with
  | zero => exact ⟨hf,rfl⟩
  | succ d ih =>
    obtain ⟨hp,he⟩ := pushContraction_balance _ _ (gold_kernel G m B β (i+d) lag) hf
    obtain ⟨hg,ht⟩ := ih (lag+1) hp
    exact ⟨hg,ht.trans he⟩

theorem goldPush_chiral (i d lag : ℕ) {z y b : Orbit (cell m B R.L (i+d)) → ℂ}
    (hz : Integrable z (city _)) (hy : Integrable y (city _)) (hb : Integrable b (city _))
    (hc : ∀ u, ChiralBound (z u) (y u) (b u)) (s : Orbit (cell m B R.L i)) :
    ChiralBound (goldPush G m B β i d lag z s) (goldPush G m B β i d lag y s)
      (goldPush G m B β i d lag b s) := by
  induction d generalizing lag with
  | zero => exact hc s
  | succ d ih =>
    have hp := gold_kernel G m B β (i+d) lag
    exact ih (lag+1) (pushContraction_balance _ _ hp hz).1
      (pushContraction_balance _ _ hp hy).1 (pushContraction_balance _ _ hp hb).1
      (pushContraction_chiral _ _ hp hz hy hb (ae_of_all _ hc))

end
end Paper.Occupied
