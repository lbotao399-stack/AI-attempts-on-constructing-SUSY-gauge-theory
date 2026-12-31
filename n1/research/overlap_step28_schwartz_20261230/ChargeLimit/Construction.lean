import ChargeLimit.Transfer

/-! The reduction at the quantifiers of Paper.SuperYangMills. No change
to the lattice measure, scale, field list, mixture or test space. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap Matrix.Norms.L2Operator
namespace ChargeLimit.Physical

/-- An integrable bound on the sum of the two vacuum readings.
It can be supplied in the mixture, even if the individual renormalization
constants have not been chosen measurably. -/
def BoundedTests (T : QuantumTheory) (b : ℝ) : Prop :=
  ∃ (W : IsWightman T) (z y w : ℂ), Interacting T ∧ w ≠ 0 ∧
    DivergenceTest (kin W) z y ∧ Cells.trace (kin W) z y ≤ b ∧
    SingleTest (kin W) z y w ∧
    (∀ α β, DoubleTest (kin W) (leftTest T z y α) (rightTest T z y β) (mixedWeight α β)) ∧
    (∀ α β, DoubleTest (kin W) (leftTest T z y α) (leftTest T z y β) 0)

def AverageTests {S : Type} [MeasurableSpace S] (P : Measure S) (T : S → QuantumTheory) : Prop :=
  ∃ b : S → ℝ, Integrable b P ∧ (∫ s, b s ∂P) ≤ 0 ∧ ∀ᵐ s ∂P, BoundedTests (T s) (b s)

def ValidSector (T : QuantumTheory) : Prop :=
  IsWightman T ∧ Interacting T ∧ Nonempty (Supersymmetry T)

open Classical in
def core (T : QuantumTheory) : QuantumTheory :=
  if W : IsWightman T then CoreDomain.model (kin W) else T

theorem core_correlations (T : QuantumTheory) {k : ℕ} (l : Fin k → Paper.Field)
    (f : (Fin k → X) → ℂ) :
    (core T).schwinger l f = T.schwinger l f := by
  unfold core
  split <;> rfl

theorem BoundedTests.nonneg {T : QuantumTheory} {b : ℝ} (h : BoundedTests T b) :
    0 ≤ b := by
  obtain ⟨W,z,y,_,_,_,_,he,_⟩ := h
  exact (Cells.trace_nonneg (kin W) z y).trans he

theorem BoundedTests.realize {T : QuantumTheory} (h : BoundedTests T 0) :
    ValidSector (core T) := by
  obtain ⟨W,z,y,w,hi,hw,hc,hb,hs,hm,hz⟩ := h
  have ht := hb.antisymm (Cells.trace_nonneg _ _ _)
  obtain ⟨a,_⟩ := (CoreDomain.core_iff (base W) z y w).mp ⟨hw,hc,ht,hs,hm,hz⟩
  rw [core,dif_pos W]
  exact ⟨CoreDomain.wightman (kin W) W,CoreDomain.interacting (kin W) hi,⟨a⟩⟩

theorem ValidSector.tests {T : QuantumTheory} (h : ValidSector T) : BoundedTests T 0 := by
  obtain ⟨W,hi,⟨a⟩⟩ := h
  have ht := CoreDomain.necessary (base W) a
  exact ⟨W,a.z,a.y,a.w,hi,ht.w_ne,ht.conserved,ht.trace.le,ht.bilinear,ht.mixed,ht.zero⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

theorem AverageTests.zero (h : AverageTests P T) :
    ∀ᵐ s ∂P, BoundedTests (T s) 0 := by
  obtain ⟨b,hb,hi,ht⟩ := h
  have hn : 0 ≤ᵐ[P] b := ht.mono fun _ hs => hs.nonneg
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hb).mp
    (hi.antisymm (integral_nonneg_of_ae hn))
  filter_upwards [ht,hz] with s hs he
  rwa [show b s = 0 from he] at hs

theorem AverageTests.realize (h : AverageTests P T) :
    ∀ᵐ s ∂P, ValidSector (core (T s)) :=
  h.zero.mono fun _ hs => hs.realize

theorem average_of_valid (h : ∀ᵐ s ∂P, ValidSector (T s)) : AverageTests P T :=
  ⟨fun _ => 0,integrable_zero _ _ _,by simp,h.mono fun _ hs => hs.tests⟩

/-- This is still a nonperturbative assertion. It contains the actual
signed lattice correlations and all the interaction requirements. -/
def ConstructionWith
    (G : ∀ {S : Type} [MeasurableSpace S], Measure S → (S → QuantumTheory) → Prop) : Prop :=
  ∃ (c : SU2 → ℝ) (N : ℕ → ℕ+) (a β : ℕ → ℝ) (Z : ℕ → Matrix Paper.Field Paper.Field ℂ)
    (S : Type) (_ : MeasurableSpace S) (P : Measure S) (T : S → QuantumTheory),
    IsCutoff c ∧ (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
    Tendsto (fun n => (N n : ℝ) * a n) atTop atTop ∧ Tendsto β atTop atTop ∧
    (∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → Z n l m = 0) ∧ IsProbabilityMeasure P ∧
    G P T ∧
    ∀ {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Fin k → Space, ℂ)), TimeOrdered f →
      Integrable (fun s => (T s).schwinger l f) P ∧
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) c (Z n) l f)
        atTop (𝓝 (∫ s, (T s).schwinger l f ∂P))

def CompactConstruction : Prop := ConstructionWith (@AverageTests)

/-- Exact reduction of the target, in both directions. Sector Hilbert
spaces, vacuum vectors and all continued functions are retained. -/
theorem construction_iff : Paper.SuperYangMills ↔ CompactConstruction := by
  constructor
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,average_of_valid hs,hl⟩
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    refine ⟨c,N,a,β,Z,S,m,P,fun s => core (T s),hc,ha,h₀,hN,hβ,hZ,hP,hs.realize,?_⟩
    intro k l f hf
    simp only [core_correlations]
    exact hl l f hf

end ChargeLimit.Physical
