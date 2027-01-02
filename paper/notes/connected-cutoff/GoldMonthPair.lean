import GoldMonthMesh

/-! Representative construction for both laws of a month, at fixed
retained level and period. Arbitrary column sites, labels and matrices
may depend on the depth. A diagonal estimate is needed only to put
the marked representative in the indicated compact set. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Paige
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ) (D b : ℝ) (w : SU2 → ℝ)
    {j : ℕ} (x : Fin j → Lattice (cell m B R.L (i+(d+1))))
    (l : Fin j → Field) (Z : Matrix Field Field ℂ)

structure GoldColumnReading (H F : C(GaugeField (cell m B R.L i * 2),ℂ)) : Prop extends
    JointReading D (retainedBeam G m B β i (d+1) b w (fun _ => 1))
      (retainedBeam G m B β i (d+1) b w (column x l Z))
      (expectation b w (column x l Z)) H F where
  budget : ∀ (r M : ℝ), Function.Injective x → 0 < r → 0 ≤ M →
    ((∏ t, ∑ p, ‖Z (l t) p‖ * pairedFactor r p) * Real.sqrt j.factorial) *
      diagonalSum x r (expectation b w) ≤ M →
    F ∈ retainedTests (cell m B R.L i) D M

theorem gold_column_readings (β : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (b : ℕ → ℝ) (w : ℕ → SU2 → ℝ)
    {j : ℕ → ℕ} (x : ∀ n, Fin (j n) → Lattice (cell m B R.L (i+(d n+1))))
    (l : ∀ n, Fin (j n) → Field) (Z : ℕ → Matrix Field Field ℂ)
    (h : ∀ᶠ n in atTop, ChiralEntry (cell m B R.L (i+(d n+1))) (b n) (w n) ∧
       |β n (i+1)*K.bind.penalty| ≤ D) :
    ∃ H F : ℕ → C(GaugeField (cell m B R.L i*2),ℂ), ∀ᶠ n in atTop, GoldColumnReading G m B (β n) i (d n) D (b n) (w n)
      (x n) (l n) (Z n) (H n) (F n) := by
  classical
  have hh (n : ℕ) : ∃ H F, ChiralEntry (cell m B R.L (i+(d n+1))) (b n) (w n) ∧
      |β n (i+1)*K.bind.penalty| ≤ D → GoldColumnReading G m B (β n) i (d n) D
        (b n) (w n) (x n) (l n) (Z n) H F := by
    by_cases he : ChiralEntry (cell m B R.L (i+(d n+1))) (b n) (w n) ∧
        |β n (i+1)*K.bind.penalty| ≤ D
    · obtain ⟨H,F,hv,ht⟩ := retainedBeam_column_joint G m B (β n) i (d n)
        he.2 he.1 (x n) (l n) (Z n)
      exact ⟨H,F,fun _ => ⟨hv,ht⟩⟩
    · exact ⟨0,0,fun hn => (he hn).elim⟩
  choose H F he using hh
  exact ⟨H,F,h.mono he⟩

theorem month_pair_readings
    (V : Grace K R L) {δ : ℝ} {B : Side} {P : Grasp V.U B δ} (U : Grace.GivenX V P)
    {q : ℕ} {u : ℝ} (hu : 1 ≤ u) (T : Month u 1 6 2 q V U)
    (m : Side) (i : ℕ) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (β β' : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, matchedX (hat R.L u (i+1)) (β n (i+1)))
    (hp : Tendsto (fun n => ∑ j ∈ Finset.range (i+(d n+1)+1), |β n j - β' n j|)
      atTop (𝓝 0))
    {j : ℕ → ℕ} (x : ∀ n, Fin (j n) → Lattice (cell m B R.L (i+(d n+1))))
    (l : ∀ n, Fin (j n) → Field) (Z Z' : ℕ → Matrix Field Field ℂ) :
    let k := fun n => i+(d n+1)
    let D := (2*hat R.L u (i+1)+1)*|K.bind.penalty|
    let sharp := fun n => actionCutoff (T.a (k n)).threshold (β n (k n)) (flowAction K.top.clip)
    let ε := goldMeshRadius R.L (lt_of_lt_of_le (by decide : 1 < 4) V.tallX)
    ∀ (w : SU2 → ℝ), IsCutoff w → (∀ g, w g ≠ 0 → size g ≤ ε) →
      ∀ c : ℝ, ∃ H F H' F' : ℕ → C(GaugeField (cell m B R.L i*2),ℂ), ∀ᶠ n in atTop,
        GoldColumnReading V.L m B (β n) i (d n) D 0 (sharp n)
          (x n) (l n) (Z n) (H n) (F n) ∧
        GoldColumnReading V.L m B (β' n) i (d n) D (β' n (k n) - c) w
          (x n) (l n) (Z' n) (H' n) (F' n) := by
  intro k D sharp ε
  have he := month_mesh_entries V U hu T m i d hd β β' hb hp
  intro w hw hs c
  obtain ⟨H,F,hF⟩ := gold_column_readings V.L m B i D β d (fun _ => 0) sharp x l Z
    (he.mono fun _ hn => hn.1)
  obtain ⟨H',F',hF'⟩ := gold_column_readings V.L m B i D β' d (fun n => β' n (k n) - c)
    (fun _ => w) x l Z' (he.mono fun _ hn => hn.2 w hw hs c)
  exact ⟨H,F,H',F',hF.and hF'⟩

end
end Paper.Occupied
