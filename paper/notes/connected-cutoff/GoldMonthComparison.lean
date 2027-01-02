import GoldMonthPair
import GoldRelative
import GoldPast

/-! Uniform in all column data, at a fixed period and retained level.
The sole comparison input is a countable list of scalar vacuum overlaps.
No comparison of marked insertions, no absolute bound on any diagonal
moment, and no convergence rate for either path are assumed. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

open YM.CF.Paige

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}

theorem gold_vacuum_readings (G : Gold K R L W) (m B : Side) (i : ℕ) (D : ℝ)
    (β : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (b : ℕ → ℝ) (w : ℕ → SU2 → ℝ)
    (h : ∀ᶠ n in atTop, ChiralEntry (cell m B R.L (i+(d n+1))) (b n) (w n) ∧
       |β n (i+1)*K.bind.penalty| ≤ D) :
    let z := fun n => retainedBeam G m B (β n) i (d n+1) (b n) (w n) (fun _ => 1)
    let e := fun n => expectation (N:=cell m B R.L (i+(d n+1))) (b n) (w n) (fun _ => 1)
    ∃ H F : ℕ → C(GaugeField (cell m B R.L i*2),ℂ), ∀ᶠ n in atTop,
       JointReading D (z n) (z n) (e n) (H n) (F n) := by
  classical
  intro z e
  have hh (n : ℕ) : ∃ H F, ChiralEntry (cell m B R.L (i+(d n+1))) (b n) (w n) ∧
      |β n (i+1)*K.bind.penalty| ≤ D → JointReading D (z n) (z n) (e n) H F := by
    by_cases he : ChiralEntry (cell m B R.L (i+(d n+1))) (b n) (w n) ∧
        |β n (i+1)*K.bind.penalty| ≤ D
    · obtain ⟨H,F,hv⟩ := retainedBeam_joint G m B (β n) i (d n) he.2 he.1 (tame_const 1)
      exact ⟨H,F,fun _ => hv⟩
    · exact ⟨0,0,fun hn => (he hn).elim⟩
  choose H F he using hh
  exact ⟨H,F,h.mono he⟩

theorem month_column_replacement
    (V : Grace K R L) {δ : ℝ} {B : Side} {P : Grasp V.U B δ} (U : Grace.GivenX V P)
    {q : ℕ} {u : ℝ} (hu : 1 ≤ u) (T : Month u 1 6 2 q V U)
    (m : Side) (i : ℕ) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (β β' : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, matchedX (hat R.L u (i+1)) (β n (i+1)))
    (hp : Tendsto (fun n => ∑ j ∈ Finset.range (i+(d n+1)+1), |β n j - β' n j|)
      atTop (𝓝 0)) :
    let k := fun n => i+(d n+1)
    let sharp := fun n => actionCutoff (T.a (k n)).threshold (β n (k n)) (flowAction K.top.clip)
    let z := fun n => retainedBeam V.L m B (β n) i (d n+1) 0 (sharp n) (fun _ => 1)
    let ε := goldMeshRadius R.L (lt_of_lt_of_le (by decide : 1 < 4) V.tallX)
    ∀ (w : SU2 → ℝ), IsCutoff w → (∀ g, w g ≠ 0 → size g ≤ ε) →
      ∀ c : ℝ,
      let z' := fun n => retainedBeam V.L m B (β' n) i (d n+1) (β' n (k n)-c) w (fun _ => 1)
      (∀ᶠ t in atTop, Tendsto
        (fun n => ∫ s, (beamProbability (z n) s - beamProbability (z' n) s) *
         star (beamProbability (z t) s - beamProbability (z' t) s) ∂city _) atTop (𝓝 0)) →
      ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ (j : ℕ) (x : Fin j → Lattice (cell m B R.L (k n))),
        Function.Injective x → ∀ (l : Fin j → Field) (Z : Matrix Field Field ℂ) (r : ℝ), 0 < r →
        let y := retainedBeam V.L m B (β n) i (d n+1) 0 (sharp n) (column x l Z)
        ‖expectation 0 (sharp n) (column x l Z) -
         ∫ s, beamProbability (z' n) s * (y s / z n s) ∂city _‖ ≤
        η * (((∏ t, ∑ p, ‖Z (l t) p‖ * pairedFactor r p) * Real.sqrt j.factorial) *
          diagonalSum x r (expectation 0 (sharp n))) := by
  intro k sharp z ε
  let D := (2*hat R.L u (i+1)+1)*|K.bind.penalty|
  have he := month_mesh_entries V U hu T m i d hd β β' hb hp
  obtain ⟨H,F,hH⟩ := gold_vacuum_readings V.L m B i D β d (fun _ => 0) sharp
    (he.mono fun _ hn => hn.1)
  intro w hw hs c z' htest η hη
  obtain ⟨H',F',hH'⟩ := gold_vacuum_readings V.L m B i D β' d (fun n => β' n (k n) - c)
    (fun _ => w) (he.mono fun _ hn => hn.2 w hw hs c)
  have hc := (joint_vacuum_converges hH hH' (joint_past_tests hH hH' htest)).norm.mul_const
    (Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i))))))
  rw [norm_zero,zero_mul] at hc
  filter_upwards [he,hH,hH',hc.eventually (gt_mem_nhds hη)] with n hn hnH hnH' heη
  intro j x hx l Z r hr y
  obtain ⟨A,G,hg⟩ := retainedBeam_joint V.L m B (β n) i (d n)
    hn.1.2 hn.1.1 (column_tame x l Z)
  have hA : A = H n := by
    apply ContinuousMap.ext
    intro g
    let s : Orbit (cell m B R.L i) := (portLinks g,Classical.arbitrary _)
    exact (hg.normalized s).trans (hnH.normalized s).symm
  subst A
  have hq := retainedBeam_column_replacement V.L m B (β n) i (d n)
    hn.1.1 x hx l Z hr hg (H' n)
  simp_rw [hnH'.normalized,hg.test] at hq
  refine hq.trans (mul_le_mul_of_nonneg_right (le_of_lt heη) ?_)
  refine mul_nonneg ?_ (diagonalSum_nonneg _ _ _)
  refine mul_nonneg (Finset.prod_nonneg fun t _ => Finset.sum_nonneg fun p _ =>
    mul_nonneg (norm_nonneg _) (pairedFactor_nonneg hr p)) (Real.sqrt_nonneg _)

end
end Paper.Occupied
