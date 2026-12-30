import SelectedSector.Roster
import XuGap.ActualSectorsRankOneAE

/-! Selection on the same probability space. Only countably many
vacuum autocorrelations and shifted original words are read. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution ι} {C : Common S F Λ}


structure Eligible (C : Common S F Λ) {Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (U : JointSpectrum Y) (B : ContinuumFields U.resolution ι) : Prop where
  ground : U.cut 0 B.vacuum = B.vacuum
  dense : Dense (↑(Submodule.span ℂ (range (fun i => value B (C.r i)))) : Set Y)
  project : ∀ i, U.cut 0 (value B (C.r i)) =
    ⟪(B.vacuum:Y),value B (C.r i)⟫_ℂ • (B.vacuum:Y)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {U : JointSpectrum Y} {B : ContinuumFields U.resolution ι}

theorem Eligible.word (e : Eligible C U B) (i : ℕ) :
    U.cut 0 (value B (C.r i)) ∈ Submodule.span ℂ ({(B.vacuum:Y)} : Set Y) := by
  rw [e.project i]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))

theorem Eligible.line (e : Eligible C U B) (x : Y) :
    U.cut 0 x ∈ Submodule.span ℂ ({(B.vacuum:Y)} : Set Y) :=
  actualSectorsRankOne_of_denseSpan U B.vacuum _ e.dense e.word x

theorem Eligible.rank (e : Eligible C U B) (x : Y) :
    U.cut 0 x = ⟪(B.vacuum:Y),x⟫_ℂ • (B.vacuum:Y) := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (e.line x)
  have h := (U.cut_band 0).hermitian (B.vacuum:Y) x
  rw [e.ground,←hc,inner_smul_right,inner_self_eq_norm_sq_to_K,B.normalized] at h
  rw [h]
  simpa using hc.symm

/-- Countable observations required before any choice of sector. -/
structure Sample (R : Roster C T G) : Prop where
  word : ∀ i, R.carries (value F (C.r i)) (fun l => value (G l) (C.r i))
  shift : ∀ i n j k, let w := (C.r i).map fun a => a.shift (jointVector (difference n j k))
                     R.carries (value F w) (fun l => value (G l) w)

variable {R : Roster C T G}

theorem fixed_of_read (R : Roster C T G)
    (h : ∀ n i j, (∫ l, ⟪((G l).vacuum:K l),
      (T l).U (difference n i j) (G l).vacuum⟫_ℂ ∂C.ν) = 1) :
    ∀ᵐ l ∂C.ν, (T l).cut 0 (G l).vacuum = (G l).vacuum := by
  apply vacuum_on_grid S T F.vacuum (fun l => ((G l).vacuum:K l)) C.ground
    (R.carries_vacuum.read R.carries_vacuum)
  intro n i j
  refine ⟨?_,?_⟩
  · by_contra ha
    exact zero_ne_one ((integral_undef ha).symm.trans (h n i j))
  · rw [h n i j,S.fixed_of_ground C.ground,inner_self_eq_norm_sq_to_K,F.normalized]
    simp

theorem Sample.select (h : Sample R) (hs : ∀ᵐ l ∂C.ν, Translates (T l) (G l))
    (hΩ : ∀ᵐ l ∂C.ν, (T l).cut 0 (G l).vacuum = (G l).vacuum) :
    ∀ᵐ l ∂C.ν, Eligible C (T l) (G l) := by
  have hp (i : ℕ) : ∀ᵐ l ∂C.ν, (T l).cut 0 (value (G l) (C.r i)) =
      ⟪((G l).vacuum:K l),value (G l) (C.r i)⟫_ℂ • ((G l).vacuum:K l) := by
    refine ground_on_grid S T (value F (C.r i)) (fun l => value (G l) (C.r i))
      (fun l => ((G l).vacuum:K l)) (Eventually.of_forall fun l => (G l).normalized)
      hΩ (h.word i).vacuum_norm.1 (h.word i).vacuum_norm.2 ?_
    intro n j k
    exact moved_word T G C.move C.ground hs hΩ (C.r i) (difference n j k)
      ((h.word i).read (h.shift i n j k))
  filter_upwards [hΩ,R.total_words h.word,ae_all_iff.2 hp] with l h0 hd he
  exact ⟨h0,hd,he⟩

#print axioms XuGap.SelectedSector.Eligible
#print axioms XuGap.SelectedSector.Eligible.word
#print axioms XuGap.SelectedSector.Eligible.line
#print axioms XuGap.SelectedSector.Eligible.rank
#print axioms XuGap.SelectedSector.Sample
#print axioms XuGap.SelectedSector.fixed_of_read
#print axioms XuGap.SelectedSector.Sample.select
end XuGap.SelectedSector
