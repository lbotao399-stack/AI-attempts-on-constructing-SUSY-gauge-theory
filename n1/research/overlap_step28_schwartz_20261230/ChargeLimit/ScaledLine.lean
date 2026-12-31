import ChargeLimit.TableMean
import ChargeLimit.LogConstruction

/-! A version of the Step 22 concentration argument with one
bilinear pair and translated adjoints. This is a test of *smeared
boundary values* and needs no uniform spacelike cluster rate. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace ChargeLimit.Ordered
open Physical GNS

def deviation (f : Test) (b r : ℝ) (c : ℂ) : Formal :=
  (weightLog b r:ℂ) • ket (pairWord (dilate r f)) - c • ket []

variable {m : Word → ℂ} {b r : ℝ} {f : Test}

lemma pair_compact (hf : HasCompactSupport (⇑f)) : CompactWord (pairWord f) := by
  have hm : HasCompactSupport (⇑(mirror f)) := by
    change IsCompact (tsupport (mirror f))
    rw [mirror_support]
    exact hf
  simp [CompactWord,pairWord,hm,hf]

lemma deviation_mem (hf : HasCompactSupport (⇑f)) (hr : 0 < r) (c : ℂ) :
    deviation f b r c ∈ compactSums ⊓ short 2 := by
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact ⟨compact_ket (pair_compact (dilate_compact hr hf)),short_ket le_rfl⟩
  · exact ⟨compact_ket (by simp [CompactWord]),short_ket (by simp)⟩

lemma deviation_read (h : InvariantState m) (f : Test) (b r : ℝ) (c : ℂ) :
    GNS.coefficient m (deviation f b r c) = samplePair m f b r - c := by
  obtain ⟨R⟩ := h.positive.space
  rw [GNS.coefficient,← R.pairing,deviation,map_sub,map_smul,map_smul,inner_sub_right,
    inner_smul_right,inner_smul_right,R.pairing,R.pairing,gram_ket,gram_ket,entry,entry,
    h.unit,mul_one,samplePair]

variable {S : Type*} [MeasurableSpace S] {P : Measure S} {M : S → Word → ℂ}
  {ρ : ℕ → ℝ} {c : ℂ} {a : ℕ → X}

theorem common_sample (hs : ∀ᵐ s ∂P, InvariantState (M s))
    (h : LineTest P M (fun n => deviation f b (ρ n) c) a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ s ∂P, Tendsto (fun n => samplePair (M s) f b (ρ (φ n))) atTop (𝓝 c) := by
  apply common_scale (x:=fun n s => samplePair (M s) f b (ρ n))
  intro ε hε
  filter_upwards [h.small hs ε hε] with n hn
  obtain ⟨u,hu,hi,hb⟩ := hn
  refine ⟨u,hu,hi,?_⟩
  filter_upwards [hs,hb] with s hw he
  rwa [deviation_read hw] at he

theorem samples_from_mean (hs : ∀ᵐ s ∂P, InvariantState (M s))
    (hm : MeanAt P M m 4) (hf : HasCompactSupport (⇑f))
    (hp : ∀ n, 0 < ρ n) (hr : Tendsto ρ atTop (𝓝[>] 0)) (hc : c ≠ 0)
    (h : Separates (fun n d => overlap m (deviation f b (ρ n) c) 0 (d • a n))) :
    ∀ᵐ s ∂P, LogSample (M s) f b := by
  have hl := hm.lineTest (V:=fun n => deviation f b (ρ n) c) (a:=a)
    (fun n => deviation_mem hf (hp n) c) le_rfl h
  obtain ⟨φ,hφ,he⟩ := common_sample hs hl
  exact he.mono fun _ ht => ⟨ρ ∘ φ,c,hr.comp hφ.tendsto_atTop,hc,ht⟩

/-- A test on the one table. Only orders zero, two and four occur.
The selected direction and sequence need not work for other probes. -/
def PairCluster (D : Data) (f : Test) (b : ℝ) : Prop :=
  ∃ (ρ : ℕ → ℝ) (a : ℕ → X) (c : ℂ), (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝[>] 0) ∧ c ≠ 0 ∧
    Separates (fun n d => overlap D.compactNumber (deviation f b (ρ n) c) 0 (d • a n))

theorem PairCluster.samples {D : S → Data} {E : Data} (h : PairCluster E f b)
    (hw : ∀ᵐ s ∂P, WightmanData (D s))
    (hm : MeanAt P (fun s => (D s).moment) E.compactNumber 4)
    (hf : HasCompactSupport (⇑f)) : ∀ᵐ s ∂P, LogSample (D s).moment f b := by
  obtain ⟨ρ,a,c,hp,hr,hc,hk⟩ := h
  exact samples_from_mean (a:=a) (hw.mono fun _ h' => h'.numbers.state) hm hf hp hr hc hk

end ChargeLimit.Ordered
