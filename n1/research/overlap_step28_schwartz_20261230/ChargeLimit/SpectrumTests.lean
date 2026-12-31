import ChargeLimit.PreTheory
import ChargeLimit.Construction

/-! The compact Ward criterion can precede the spectral proof.
Neither the Reeh–Schlieder argument nor short spectator tests enter
this implication. All spectator words here have arbitrary length. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Physical

structure ConeTests {T : QuantumTheory} (V : Kinematics T) (z y : ℂ) : Prop where
  conserved : DivergenceTest V z y
  trace : Cells.trace V z y = 0
  mixed : ∀ i j, DoubleTest V (leftTest T z y i) (rightTest T z y j) (mixedWeight i j)

variable {T : QuantumTheory} {z y w : ℂ}

theorem ConeTests.on_words (W : SectorBase T) (D : WordCore W)
    (h : ConeTests (kinBase W) z y) : SpectrumCondition T := by
  let c := (divergence_iff D).mp h.conserved
  obtain ⟨⟨Q,S⟩,p,_⟩ := (Cells.charge_criterion W D c).mpr h.trace
  exact spectrum_of_pair W D p fun i j => CompactClosure.extend D
    ((cross_eq (kinBase W) c i j).mpr (h.mixed i j))

open CoreDomain in
theorem ConeTests.spectrum (W : SectorBase T) (h : ConeTests (kinBase W) z y) :
    SpectrumCondition T := by
  let V := kinBase W
  let W' := prior V W
  have he : ConeTests (kinBase W') z y :=
    ⟨(divergence_test V (kinBase W') z y).mpr h.conserved,(CoreDomain.trace V _ z y).trans h.trace,
      fun i j => (double_test V (kinBase W') (left_lift V z y i) (right_lift V z y j) _).mpr
        (h.mixed i j)⟩
  exact on_words (T:=model V) W' (word_domain V W) he

theorem WardData.wightman (W : PreTheory T) (h : WardData W.toKinematics z y w) :
    IsWightman T :=
  W.complete (ConeTests.spectrum W.toSectorBase
    (z:=z) (y:=y) ⟨h.conserved,h.trace,h.mixed⟩)

def PriorSectors {S : Type} [MeasurableSpace S] (P : Measure S) (T : S → QuantumTheory) : Prop :=
  ∀ᵐ s ∂P, ∃ (W : PreTheory (T s)) (z y w : ℂ), Interacting (T s) ∧
    WardData W.toKinematics z y w

def PriorConstruction : Prop := ConstructionWith (@PriorSectors)

theorem prior_iff : Paper.SuperYangMills ↔ PriorConstruction := by
  constructor
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    refine ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,?_,hl⟩
    filter_upwards [hs] with s h
    obtain ⟨W,hi,⟨A⟩⟩ := h
    exact ⟨prior_data W,A.z,A.y,A.w,hi,CoreDomain.necessary W A⟩
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    apply construction_iff.mpr
    refine ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,?_,hl⟩
    refine ⟨fun _ => 0,integrable_zero _ _ _,by simp,?_⟩
    filter_upwards [hs] with s h
    obtain ⟨W,z,y,w,hi,ht⟩ := h
    exact ⟨ht.wightman W,z,y,w,hi,ht.w_ne,ht.conserved,ht.trace.le,ht.bilinear,
      ht.mixed,ht.zero⟩

end ChargeLimit.Physical
