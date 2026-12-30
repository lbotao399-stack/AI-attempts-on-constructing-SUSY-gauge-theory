import SelectedSector.ApplyBundle

/-! An increasing exhaustion with prescribed common thresholds.
The exceptional null set is taken once, also for the exact
spectral projection and the pure registered gap at each level. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3300000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}
    {Z : Catalogue W} {a : OriginalRealCompactTest} {R : Bundle D X C}

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
    {I₀ : Labels b q bar} {X₀ : Sites} {g : G}


variable (N : Laws J₀ F)

def Exhaustion (R : Bundle D X C) (N : Laws J₀ F) (ξ : ℂ) : Prop :=
  ∃ A : ℕ → Set Λ, Monotone A ∧
    (∀ n, PatchGap C R.raw J₀ ξ (A n) (1/((n:ℝ)+1)) ∧
      ∀ l ∈ A n, RegisteredGap R N ξ (1/((n:ℝ)+1)) l) ∧
    (⋃ n, A n) =ᵐ[C.ν] univ ∧ Tendsto (fun n => C.ν.real (A n)) atTop (𝓝 1)

theorem CommonSurvey.exhaust (t : CommonSurvey R J₀ Z a) (hn : ξ ≠ 0)
    (realized : ∀ᵐ l ∂C.ν, Registered R N ξ l ∧ Realized (R.raw l) C J₀ ξ) :
    Exhaustion R N ξ := by
  letI := C.probability
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let E (n : ℕ) := {l | (R.spectrum l).HP (r n) = 0}
  have hm (n) : NullMeasurableSet (E n) C.ν :=
    t.sample.event (Eventually.of_forall fun l => (R.raw l).translates)
      (Eventually.of_forall fun l => (R.raw l).ground) (hr n).le
  choose B hB hb he using fun n => (hm n).exists_measurable_subset_ae_eq
  obtain ⟨U,sub,hU,hu⟩ := exists_measurable_superset_of_null (ae_iff.mp realized)
  have good (l) (hl : l ∉ U) : Registered R N ξ l ∧ Realized (R.raw l) C J₀ ξ := by
    by_contra h
    exact hl (sub h)
  let A (n : ℕ) := (⋃ i ≤ n, B i) \ U
  have hA : Monotone A := by
    intro i j hij l hl
    obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp hl.1
    exact ⟨mem_iUnion₂.mpr ⟨k,hk.trans hij,h⟩,hl.2⟩
  have ha (n) : MeasurableSet (A n) :=
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hb i).diff hU
  have hz (n) (l) (hl : l ∈ A n) : (R.spectrum l).HP (r n) = 0 := by
    obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp hl.1
    exact lower_event (T:=R.spectrum) (l:=l) (d:=r k)
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) (hB k h)
  have h₀ : (⋃ n, A n) =ᵐ[C.ν] univ := by
    have hu' : ∀ᵐ l ∂C.ν, l ∉ U := by
      rw [ae_iff]
      simpa only [not_not,setOf_mem_eq] using hu
    filter_upwards [hu',ae_all_iff.mpr he] with l hl heq
    apply propext
    refine iff_of_true ?_ (mem_univ l)
    obtain ⟨d,hd,h⟩ := (good l hl).2.exists_energy
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd)).exists
    have he' : l ∈ E n ↔ l ∈ B n := Iff.of_eq (heq n).symm
    exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨n,le_rfl,he'.mp
      (lower_event (T:=R.spectrum) (l:=l) hn.le h)⟩,hl⟩
  refine ⟨A,hA,fun n => ?_,h₀,?_⟩
  · have h := t.sample.patch (U:=R.raw) (ha n) (hr n) (fun l hl => (good l hl.2).2) (hz n)
    exact ⟨h,fun l hl => (good l hl.2).1.with_gap N hn (h.pure l hl)⟩
  · have hm' : C.ν.real (⋃ n, A n) = 1 := by
      rw [measureReal_congr h₀,measureReal_def,measure_univ,ENNReal.toReal_one]
    rw [← hm']
    exact (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp (tendsto_measure_iUnion_atTop hA)

#print axioms XuGap.SelectedSector.Exhaustion
#print axioms XuGap.SelectedSector.CommonSurvey.exhaust
end XuGap.SelectedSector
