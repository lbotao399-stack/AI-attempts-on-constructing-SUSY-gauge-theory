import Step05ActualFirstOriginalPhysicalPrRoster432
import Step05ActualFirstTypedOwnerAncillaryAssembly432

/-! Actual original five mandatory Pr profiles: unit bound at the
actual used-completed held draw. Only original profile range is
needed; the individual q value is a genuine literal zero/one. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualChosenSeedSector851
variable (N M:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {F B C K I R KLabel:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C][Fintype I][DecidableEq I][Fintype R]
variable (w:Windows I (Link (N*2).val×Fin 3))
variable (A:Rows (Link (N*2).val×Fin 3) R)(g:ℝ)
variable (heldX:(I→ℝ)→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (regular:Finset (Link (N*2).val))(Sf:Finset F)(Sn:Finset B)
variable (selectedK:Finset KLabel)(originalSupport:KLabel→Finset (NativeSite (N*2).val))
variable (χ:ℝ→ℝ)(δ W:ℝ)
variable (chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ)

theorem actualFirstOriginalHeldPrModulus432 (z:I→ℝ)
    (hχ:∀u,0≤χ u∧χ u≤1)
    (hChart:∀e a,0≤chart e a∧chart e a≤1)
    (hHaar:∀e a,0≤haarExtension e a∧haarExtension e a≤1)
    (p:ActualFirstOriginalPhysicalPr432 N F B regular):
    ‖actualFirstOriginalHeldPrValue432 N M w A g heldX regular Sf Sn
      selectedK originalSupport χ δ W chart haarExtension z p‖≤1:=by
  classical
  unfold actualFirstOriginalHeldPrValue432
  rcases p with p|q
  · simp only [actualFirstOriginalPrValue432]
    have hv:0≤actualFirstRawDefaultValue432 (heldX z) χ δ W (.inl p) ∧
      actualFirstRawDefaultValue432 (heldX z) χ δ W (.inl p)≤1 := by
      simp only [actualFirstRawDefaultValue432,smallProfile]
      apply hχ
    split_ifs <;> rw [Complex.norm_real,abs_of_nonneg (by linarith [hv.1,hv.2])] <;> linarith [hv.1,hv.2]
  rcases q with b|q
  · simp only [actualFirstOriginalPrValue432]
    have hv:0≤actualFirstRawDefaultValue432 (heldX z) χ δ W (.inr b) ∧
      actualFirstRawDefaultValue432 (heldX z) χ δ W (.inr b)≤1 := by
      simp only [actualFirstRawDefaultValue432,smallProfile]
      apply hχ
    split_ifs <;> rw [Complex.norm_real,abs_of_nonneg (by linarith [hv.1,hv.2])] <;> linarith [hv.1,hv.2]
  rcases q with x|q
  · simp only [actualFirstOriginalPrValue432]
    split_ifs
    · unfold actualOriginalQValue432
      split_ifs <;> norm_num
    · norm_num
  rcases q with e|e
  · simp only [actualFirstOriginalPrValue432,actualHeldBroadChartValue432,Complex.norm_real]
    exact (abs_of_nonneg (hChart e.1 _).1).trans_le (hChart e.1 _).2
  · simp only [actualFirstOriginalPrValue432,actualHeldBroadChartValue432,Complex.norm_real]
    have h1:=hHaar e.1 (fun c=>actualHeldCoordinate w A g z (e.1,c))
    have h2:0≤actualHeldRegularHaarRatio432 w A g z e.1 ∧
      actualHeldRegularHaarRatio432 w A g z e.1≤1 := by
      simpa [actualHeldRegularHaarRatio432,actualRegularHaarChartRatio432,
        actualFirstRealHaarRatio432] using
        actualFirstRealHaarRatioCap432 (Real.sqrt (∑c:Fin 3,
          (actualHeldCoordinate w A g z (e.1,c))^2))
    rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    exact mul_le_one₀ h1.2 h2.1 h2.2

end Step17Source.Occupied.Marked
