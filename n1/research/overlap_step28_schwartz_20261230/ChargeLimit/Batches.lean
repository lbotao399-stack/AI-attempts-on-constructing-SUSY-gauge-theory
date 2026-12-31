import ChargeLimit.ProbeRank
import ChargeLimit.Counted

/-! The finite batches may use different triples. A batch uses one
triple for all its entries. The vacuum bound is fixed across batches. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Physical.TestFamily
variable (B : TestFamily) {T : QuantumTheory} {b : ℝ}

abbrev Batch := {s : Finset B.Probe // s.card ≤ 6}

instance : Countable B.Batch := by
  unfold Batch
  infer_instance

def checkBatch (T : QuantumTheory) (b : ℝ) (s : B.Batch) : Prop :=
  ∃ (W : IsWightman T) (z y w : ℂ), Interacting T ∧ w ≠ 0 ∧
    Cells.trace (kin W) z y ≤ b ∧ ∀ p ∈ s.val, B.Pass (kin W) z y w p

theorem common (h : ∀ s : B.Batch, B.checkBatch T b s) :
    ∃ (W : IsWightman T) (z y w : ℂ), Interacting T ∧ w ≠ 0 ∧
      Cells.trace (kin W) z y ≤ b ∧ ∀ p, B.Pass (kin W) z y w p := by
  obtain ⟨W,_⟩ := h ⟨∅,by simp⟩
  obtain ⟨s,hc,hs⟩ := B.determining (kin W)
  obtain ⟨_,z,y,w,hi,hw,ht,hp⟩ := h ⟨s,hc⟩
  exact ⟨W,z,y,w,hi,hw,ht,(hs z y w).mp hp⟩

theorem batch_iff : (∀ s : B.Batch, B.checkBatch T 0 s) ↔ BoundedTests T 0 := by
  rw [bounded_iff]
  constructor
  · intro h
    obtain ⟨W,z,y,w,hi,hw,ht,hp⟩ := B.common h
    exact ⟨z,y,w,W,hi,(B.all_tests W _ _ _).mpr
      ⟨hw,ht.antisymm (Cells.trace_nonneg _ _ _),hp⟩⟩
  · rintro ⟨z,y,w,W,hi,h⟩ s
    exact ⟨W,z,y,w,hi,h.w_ne,h.trace.le,fun p _ => ((B.all_tests W _ _ _).mp h).2.2 p⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}

/-- Each batch may have its own exceptional set of sectors and its
own solutions. Even the bound b need only have a nonpositive mean. -/
def BatchTests (P : Measure S) (R : S → QuantumTheory) : Prop :=
  ∃ b : S → ℝ, Integrable b P ∧ (∫ t, b t ∂P) ≤ 0 ∧
    ∀ s : B.Batch, ∀ᵐ t ∂P, B.checkBatch (R t) (b t) s

theorem batch_tests_iff : B.BatchTests P R ↔ AverageTests P R := by
  constructor
  · rintro ⟨b,hb,hi,hs⟩
    have ha := ae_all_iff.mpr hs
    have hn : 0 ≤ᵐ[P] b := by
      filter_upwards [ha] with t ht
      obtain ⟨W,z,y,_,_,_,hle,_⟩ := ht ⟨∅,by simp⟩
      exact (Cells.trace_nonneg (kin W) z y).trans hle
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hb).mp
      (hi.antisymm (integral_nonneg_of_ae hn))
    refine ⟨fun _ => 0,integrable_zero _ _ _,by simp,?_⟩
    filter_upwards [ha,hz] with t ht he
    rw [show b t = 0 from he] at ht
    exact B.batch_iff.mp ht
  · intro h
    exact ⟨fun _ => 0,integrable_zero _ _ _,by simp,fun s =>
      h.zero.mono fun _ ht => B.batch_iff.mpr ht s⟩

def BatchConstruction : Prop := ConstructionWith (fun {_} [_] => B.BatchTests)

theorem batch_construction_iff : Paper.SuperYangMills ↔ B.BatchConstruction := by
  rw [construction_iff]
  constructor
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,B.batch_tests_iff.mpr hs,hl⟩
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,B.batch_tests_iff.mp hs,hl⟩

end ChargeLimit.Physical.TestFamily
