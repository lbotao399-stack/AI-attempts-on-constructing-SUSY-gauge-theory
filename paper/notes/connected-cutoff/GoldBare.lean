import GoldBalance

/-! # Initial and retained vacuum contractions of a balanced native history -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ComplexOrder
noncomputable section

theorem sourceBeam_bare {a B L : Side} {j r : ℕ} {o : Odd L.val}
    {Y : Pricing j L o (Vault.Thread j)} {δ d e : ℝ}
    (P : Grasp Y B δ) (clip : RG.Clip) (b : ℝ) {p : RG.BudgetPoint}
    {A : Loom (mid a B)} (hr : Roof (mid a B) d e r A) (ht : p.threshold ≤ d)
    (he : e ≤ δ) (k : P.roundZ ≤ (mid a B).val) (u : Orbit (mid a B)) :
    beamZ _ (bareVector P clip b p.threshold u.1) =
      sourceBeam 0 (actionCutoff p.threshold b (flowAction clip)) (fun _ => 1) u := by
  classical
  let U := readLinks u
  change inner ℂ (mateK (mid a B)) (bareVector P clip b p.threshold (portLinks U)) =
    seaDensity 0 (actionCutoff p.threshold b (flowAction clip)) (fun _ => 1) U
  rw [seaDensity,bareVector,bare_weight]
  by_cases h : ∀ z, SU.group.chord (YM.Lattice.faceValue (portLinks U) z) ≤ p.threshold
  · have hg := roof_guard hr ht he (portLinks U) h
    have hu := guard_regular (N:=mid a B) U hg (by linarith only [P.baseY.2.1])
    rw [if_pos h,if_pos h,inner_smul_right,Complex.ofReal_exp,Complex.ofReal_neg,
      amplitude,map_one,act_one,physical_vacuum _ _ hu]
    exact congrArg (_ * ·) (native_vacuum P U k hg (opposite _))
  · rw [if_neg h,if_neg h,inner_zero_right,Complex.ofReal_zero,zero_mul]

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    {δ e t : ℝ} {B : Side} {Y : Pricing K.j R.L R.odd_side (Vault.Thread K.j)}
    (G : Gold K R L W) (P : Grasp Y B δ) (m : Side) (β : ℕ → ℝ) (i d : ℕ)

/-- The hypotheses on the vector family are exactly the top equality,
step and partition balance. In particular there is no norm or integrability
estimate on those vectors among the assumptions. -/
theorem gold_bare_identify
    (q : Chi) (a : ℝ) (S : ∀ j, Loom (cell m B R.L j))
    {r : ℕ} (hr : Roof _ t e r (S (i+d))) (p : RG.BudgetPoint)
    (ht : p.threshold ≤ t) (he : e ≤ δ) (hd : 0 < δ)
    (hk : ∀ j, P.roundZ ≤ (cell m B R.L j).val)
    (hg : ∀ j < i+d, ∀ (F : Forest (ratio (apt m B R.L j)))
      (Z : Pane (cell m B R.L (j+1))) (s : Orbit (cell m B R.L j)),
      JointB (apt m B R.L j) (seine (apt m B R.L j) F q a Z (S j s),S j s) e)
    (M : ℕ → Tulip.Male)
    (h : ChiralEntry (cell m B R.L (i+d)) 0
      (actionCutoff p.threshold (β (i+d)) (flowAction K.top.clip)))
    (v : ∀ j, Orbit (cell m B R.L j) → Phys (cell m B R.L j))
    (hb : ∀ u, v (i+d) u = bareVector P K.top.clip (β (i+d)) p.threshold u.1)
    (hz : ∀ j ≤ i+d, (∫ s, beamZ _ (v j s) ∂city _) = ∫ u, beamZ _ (v (i+d) u) ∂city _)
    (hs : ∀ j < i+d, ∃ Q : Op Slot, ∀ᵐ s ∂city _, v j s = ∫ u,
      forestTransfer (apt m B R.L j) (G.op (i+d-1-j) (kint m B R.L j))
        (S j) (S (j+1)) q a Q (β (j+1)) (M (j+1)) (v (j+1)) K.j s u ∂city _) :
    (fun s => beamZ _ (v i s)) =ᵐ[city _]
      retainedBeam G m B β i d 0 (actionCutoff p.threshold (β (i+d)) (flowAction K.top.clip))
        (fun _ => 1) := by
  refine retainedBeam_identify G m B β i d h (fun j u => beamZ _ (v j u)) ?_ hz ?_
  · funext u
    rw [hb u]
    exact sourceBeam_bare P K.top.clip (β (i+d)) hr ht he (hk _) _
  · intro j hj
    obtain ⟨Q,hQ⟩ := hs j hj
    exact forest_push_or_zero P (apt m B R.L j) (G.op (i+d-1-j) (kint m B R.L j))
      (S j) (S (j+1)) q a Q (β (j+1)) (M (j+1)) rfl (hk j) (hg j hj) he hd _ _ hQ

end
end Paper.Occupied
