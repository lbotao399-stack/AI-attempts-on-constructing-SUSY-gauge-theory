import ChargeLimit.ProbeCore
import ChargeLimit.Construction

/-! The exceptional null set in a mixture may depend on the individual
test. The same three coefficients have to work for all tests. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Physical

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

theorem bounded_iff (R : QuantumTheory) :
    BoundedTests R 0 ↔ ∃ (z y w : ℂ) (W : IsWightman R),
      Interacting R ∧ WardData (kin W) z y w := by
  constructor
  · rintro ⟨W,z,y,w,hi,hw,hc,ht,hb,hm,hz⟩
    exact ⟨z,y,w,W,hi,hw,hc,ht.antisymm (Cells.trace_nonneg _ _ _),hb,hm,hz⟩
  · rintro ⟨z,y,w,W,hi,h⟩
    exact ⟨W,z,y,w,hi,h.w_ne,h.conserved,h.trace.le,h.bilinear,h.mixed,h.zero⟩

namespace TestFamily
variable (B : TestFamily)

/-- Countably many families of scalar tests. No uniform exceptional set
is required as input, nor a measurable selection theorem for z,y,w. -/
def CountedTests (P : Measure S) (T : S → QuantumTheory) : Prop :=
  ∃ (z y w : S → ℂ) (b : S → ℝ), Integrable b P ∧ (∫ s, b s ∂P) ≤ 0 ∧
    (∀ᵐ s ∂P, ∃ W : IsWightman (T s), Interacting (T s) ∧ w s ≠ 0 ∧
      Cells.trace (kin W) (z s) (y s) ≤ b s) ∧
    ∀ p : B.Probe, ∀ᵐ s ∂P, ∀ W : IsWightman (T s),
      B.Pass (kin W) (z s) (y s) (w s) p

theorem counted_iff : B.CountedTests P T ↔ AverageTests P T := by
  constructor
  · rintro ⟨z,y,w,b,hb,hi,ht,hp⟩
    have hn : 0 ≤ᵐ[P] b := by
      filter_upwards [ht] with s hs
      obtain ⟨W,_,_,he⟩ := hs
      exact (Cells.trace_nonneg _ _ _).trans he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hb).mp
      (hi.antisymm (integral_nonneg_of_ae hn))
    refine ⟨fun _ => 0,integrable_zero _ _ _,by simp,?_⟩
    filter_upwards [ht,hz,ae_all_iff.mpr hp] with s hs he h
    obtain ⟨W,hw,hnw,hle⟩ := hs
    rw [show b s = 0 from he] at hle
    have h₀ := hle.antisymm (Cells.trace_nonneg _ _ _)
    exact (bounded_iff _).mpr ⟨z s,y s,w s,W,hw,
      (B.all_tests W _ _ _).mpr ⟨hnw,h₀,fun p => h p W⟩⟩
  · intro h
    have hc (s : S) : ∃ z y w, BoundedTests (T s) 0 →
        ∃ W : IsWightman (T s), Interacting (T s) ∧ WardData (kin W) z y w := by
      by_cases hs : BoundedTests (T s) 0
      · obtain ⟨z,y,w,hc⟩ := (bounded_iff _).mp hs
        exact ⟨z,y,w,fun _ => hc⟩
      exact ⟨0,0,0,fun he => (hs he).elim⟩
    choose z y w hw using hc
    refine ⟨z,y,w,fun _ => 0,integrable_zero _ _ _,by simp,?_,?_⟩
    · filter_upwards [h.zero] with s hs
      obtain ⟨W,hi,hd⟩ := hw s hs
      exact ⟨W,hi,hd.w_ne,hd.trace.le⟩
    · intro p
      filter_upwards [h.zero] with s hs
      intro W
      obtain ⟨V,_,hd⟩ := hw s hs
      exact ((B.all_tests V _ _ _).mp hd).2.2 p

def CountedConstruction : Prop := ConstructionWith (fun {_} [_] => B.CountedTests)

/-- Same signed lattice correlations, same full test space for the
scaling limit. Only the supersymmetry part is reduced to countably
many compact tests and one vacuum bound. -/
theorem counted_construction_iff : Paper.SuperYangMills ↔ B.CountedConstruction := by
  rw [construction_iff]
  constructor
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,B.counted_iff.mpr hs,hl⟩
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,B.counted_iff.mp hs,hl⟩

end TestFamily
end ChargeLimit.Physical
