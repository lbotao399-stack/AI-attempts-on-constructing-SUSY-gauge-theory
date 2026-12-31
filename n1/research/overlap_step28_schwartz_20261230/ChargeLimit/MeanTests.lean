import ChargeLimit.BatchLimit
import ChargeLimit.Counted
import ChargeLimit.Mean

/-! A countable family of approximate scalar tests in a sector
mixture. The bound in the mean, the null set and the rational fits
may all change with the finite batch and the accuracy. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Physical
abbrev RationalFit := Fin 3 → ℚ × ℚ

def gaussianRat (a : ℚ × ℚ) : ℂ :=
  Complex.equivRealProdCLM.symm ((a.1 : ℝ),(a.2 : ℝ))

def rationalFit (x : RationalFit) : Fit := fun i => gaussianRat (x i)

lemma rational_dense : DenseRange rationalFit := by
  have h : DenseRange (fun q : ℚ => (q:ℝ)) := Rat.denseRange_cast
  have hd : DenseRange gaussianRat := Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (h.prodMap h) Complex.equivRealProdCLM.symm.continuous
  exact DenseRange.piMap (f:=fun _ : Fin 3 => gaussianRat) (fun _ => hd)

namespace TestFamily
variable (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
    {T : S → QuantumTheory}

theorem rational (R : QuantumTheory) (s : B.Small) {ε : ℝ} (hε : 0 < ε)
    (h : BoundedTests R 0) :
    ∃ W : IsWightman R, Interacting R ∧ ∃ x : RationalFit, ‖B.data (kin W) s.val (rationalFit x)‖ ≤ ε := by
  obtain ⟨z,y,w,W,hi,hd⟩ := (bounded_iff R).mp h
  obtain ⟨x,hx⟩ := (B.approximate_iff W hi).mpr ⟨z,y,w,hd⟩ s ε hε
  obtain ⟨q,hq⟩ := rational_dense.exists_mem_open
    (isOpen_lt (B.data_continuous (kin W) s.val).norm continuous_const) ⟨x,hx⟩
  exact ⟨W,hi,q,le_of_lt hq⟩

def MeanTests (P : Measure S) (T : S → QuantumTheory) : Prop :=
  ∀ s : B.Small, ∀ ε : ℝ, 0 < ε →
    ∃ b : S → ℝ, (∀ t, 0 ≤ b t) ∧ Integrable b P ∧ (∫ t, b t ∂P) ≤ ε ∧
      ∀ᵐ t ∂P, ∃ W : IsWightman (T t), Interacting (T t) ∧
        ∃ x : RationalFit, ‖B.data (kin W) s.val (rationalFit x)‖ ≤ b t

theorem mean_sufficient (h : B.MeanTests P T) : AverageTests P T := by
  have ha (s : B.Small) := mean_to_point (P:=P)
    (C:=fun t r => ∃ W : IsWightman (T t), Interacting (T t) ∧
      ∃ x : RationalFit, ‖B.data (kin W) s.val (rationalFit x)‖ ≤ r) (h s)
  refine ⟨fun _ => 0,integrable_zero _ _ _,by simp,?_⟩
  filter_upwards [ae_all_iff.mpr ha] with t ht
  obtain ⟨_,_,W,hi,_⟩ := ht ⟨∅,by simp⟩ 1 one_pos
  have hc (s : B.Small) : B.Approximate (kin W) s.val := by
    intro ε hε
    obtain ⟨_,hr,_,_,q,hq⟩ := ht s ε hε
    exact ⟨rationalFit q,hq.trans_lt hr⟩
  obtain ⟨z,y,w,hd⟩ := (B.approximate_iff W hi).mp hc
  exact (bounded_iff _).mpr ⟨z,y,w,W,hi,hd⟩

theorem mean_tests_iff [IsProbabilityMeasure P] :
    B.MeanTests P T ↔ AverageTests P T := by
  refine ⟨B.mean_sufficient,fun h s ε hε => ?_⟩
  exact ⟨fun _ => ε,fun _ => hε.le,integrable_const _,by simp,
    h.zero.mono fun _ ht => B.rational _ s hε ht⟩

def MeanConstruction : Prop := ConstructionWith (fun {_} [_] => B.MeanTests)

theorem mean_construction_iff : Paper.SuperYangMills ↔ B.MeanConstruction := by
  rw [construction_iff]
  constructor
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    haveI := hP
    exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,B.mean_tests_iff.mpr hs,hl⟩
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,B.mean_sufficient hs,hl⟩

end TestFamily
end ChargeLimit.Physical
