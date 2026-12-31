import ChargeLimit.MeanAttain

/-! The unseparated criterion. This version uses an integrable
six-point hierarchy and tests a common triple of current coefficients.
Those are genuine restrictions compared with ShortConstruction. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Physical

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

def CommonWard (P : Measure S) (T : S → QuantumTheory) : Prop :=
  ∃ x : Fit, ∀ᵐ s ∂P, ∃ W : IsWightman (T s),
    Interacting (T s) ∧ WardData (kin W) (x 0) (x 1) (x 2)

theorem CommonWard.sectors (h : CommonWard P T) : AverageTests P T := by
  obtain ⟨x,hx⟩ := h
  refine ⟨fun _ => 0,integrable_zero _ _ _,by simp,?_⟩
  filter_upwards [hx] with s hs
  exact (bounded_iff _).mpr ⟨x 0,x 1,x 2,hs⟩

namespace TestFamily
variable (B : TestFamily) {M : Moment.Functional}

theorem exact_mean_iff (h : Moment.Represents P T 6 M)
    (hw : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s)) (x : Fit) :
    (Moment.cost M x = 0 ∧ ∀ q, B.momentError M q (x 0) (x 1) (x 2) 1 = 0) ↔
      ∀ᵐ s ∂P, ∃ W : IsWightman (T s), Interacting (T s) ∧
        WardData (kin W) (x 0) (x 1) (x 2) := by
  have ha : ∀ᵐ s ∂P, IsWightman (T s) := hw.mono fun _ => And.left
  rw [and_congr_right (fun ht => B.mean_operators h ha x 1 ht),h.cost_zero ha,← eventually_and]
  apply eventually_congr
  filter_upwards [hw] with s hs
  obtain ⟨W,hi⟩ := hs
  rw [Moment.cost_eq (kin W),B.all_operators W,B.physical_equations]
  exact ⟨fun he => ⟨W,hi,(B.checks_iff W hi).mpr he⟩,fun ⟨_,_,h'⟩ => (B.checks_iff W hi).mp h'⟩

theorem common_fit_iff (h : Moment.Represents P T 6 M)
    (hw : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s)) :
    (∀ s : B.MomentBatch, B.MeanFit M s.val) ↔ CommonWard P T := by
  constructor
  · intro he
    obtain ⟨s,hs⟩ := B.determining_mean M
    obtain ⟨x,hx⟩ := B.mean_attain h (hw.mono fun _ => And.left) hs (he s)
    obtain ⟨hz,ht⟩ := (B.meanData_zero _ _ _).mp hx
    exact ⟨x,(B.exact_mean_iff h hw x).mp ⟨ht,(hs _ _ _ _).mp hz⟩⟩
  · rintro ⟨x,hx⟩ s ε hε
    obtain ⟨ht,hz⟩ := (B.exact_mean_iff h hw x).mpr hx
    have he : B.meanData M s.val x = 0 :=
      (B.meanData_zero _ _ _).mpr ⟨fun q _ => hz q,ht⟩
    exact rational_dense.exists_mem_open
      (isOpen_lt (B.meanData_continuous M s.val).norm (continuous_const (y:=ε)))
      ⟨x,by change ‖B.meanData M s.val x‖ < ε; rwa [he,norm_zero]⟩

def CommonTests (P : Measure S) (T : S → QuantumTheory) : Prop :=
  (∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s)) ∧
    ∃ M, Moment.Represents P T 6 M ∧ ∀ s : B.MomentBatch, B.MeanFit M s.val

theorem common_tests_iff : B.CommonTests P T ↔ Moment.Raw P T 6 ∧ CommonWard P T := by
  constructor
  · rintro ⟨hw,M,hM,h⟩
    exact ⟨hM.raw,(B.common_fit_iff hM hw).mp h⟩
  · rintro ⟨hr,h⟩
    obtain ⟨M,hM⟩ := hr.represents
    have hw : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s) := by
      obtain ⟨x,hx⟩ := h
      filter_upwards [hx] with s hs
      obtain ⟨W,hi,_⟩ := hs
      exact ⟨W,hi⟩
    exact ⟨hw,M,hM,(B.common_fit_iff hM hw).mpr h⟩

def CommonConstruction : Prop := ConstructionWith (fun {_} [_] => B.CommonTests)

theorem of_common_construction (h : B.CommonConstruction) : Paper.SuperYangMills := by
  apply construction_iff.mpr
  obtain ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩ := h
  exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,(B.common_tests_iff.mp hs).2.sectors,hl⟩

end TestFamily
end ChargeLimit.Physical
