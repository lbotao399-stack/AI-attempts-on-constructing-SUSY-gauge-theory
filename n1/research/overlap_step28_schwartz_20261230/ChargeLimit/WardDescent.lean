import ChargeLimit.WardInsertion
import ChargeLimit.WardAverage

/-! Transfer supersymmetry with the exact same coefficients. There is no
averaging of charge operators acting on different Hilbert spaces. The
forward implication uses compact moments through order six, the vacuum
trace and countable probes. Each sector constructs its own limits. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Physical.Moment
open CoreDomain
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
  {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}

theorem Represents.trace (h : Represents P R 6 (value T)) (V : Kinematics T)
    (hR : ∀ᵐ s ∂P, IsWightman (R s)) (z y : ℂ) :
    Cells.trace V z y = 0 ↔ ∀ᵐ s ∂P, ∃ U : IsWightman (R s), Cells.trace (kin U) z y = 0 := by
  let x : Fit := ![z,y,0]
  have hc := h.cost_zero hR x
  rw [cost_eq V] at hc
  refine hc.trans ?_
  apply eventually_congr
  filter_upwards [hR] with s U
  rw [cost_eq (kin U)]
  exact ⟨fun ht => ⟨U,ht⟩,fun ⟨_,ht⟩ => ht⟩

theorem Represents.ward_core (h : Represents P R 6 (value T)) (D : WordCore W)
    (hR : ∀ᵐ s ∂P, IsWightman (R s)) (hw : WardData (kinBase W) z y w) :
    ∀ᵐ s ∂P, ∃ U : IsWightman (R s), WardData (kin U) z y w := by
  obtain ⟨B⟩ := test_family_exists
  have he := ((insertion_iff D).mp hw).2.2
  have ha : ∀ᵐ s ∂P, ∀ i, B.insertOp i z y w 1 (R s) = 0 := by
    apply ae_all_iff.mpr
    intro i
    exact h.transfer hR (B.insert_form i z y w 1) (degree_le _)
      (he _ _ (B.inside _ i.2.1.property) i.2.2)
  filter_upwards [ha,(h.trace (kinBase W) hR z y).mp hw.trace] with s hs ht
  obtain ⟨U,hu⟩ := ht
  exact ⟨U,(B.all_tests U z y w).mpr ⟨hw.w_ne,hu,(B.physical_equations (kin U) z y w).mp
    ((B.all_operators U z y w 1).mp hs)⟩⟩

theorem Represents.ward (h : Represents P R 6 (value T)) (W : SectorBase T)
    (hR : ∀ᵐ s ∂P, IsWightman (R s)) (hw : WardData (kinBase W) z y w) :
    ∀ᵐ s ∂P, ∃ U : IsWightman (R s), WardData (kin U) z y w :=
  (h.restrict W).ward_core (word_domain (kinBase W) W) hR
    ((ward_data (kinBase W) (kinBase (prior (kinBase W) W)) z y w).mpr hw)

theorem Represents.charges (h : Represents P R 6 (value T)) (W : SectorBase T)
    (hR : ∀ᵐ s ∂P, ∃ U : IsWightman (R s), WordDomain U)
    (hw : WardData (kinBase W) z y w) :
    ∀ᵐ s ∂P, ∃ a : Supersymmetry (R s), a.z = z ∧ a.y = y ∧ a.w = w := by
  have hu := hR.mono fun _ ⟨U,_⟩ => U
  filter_upwards [hR,h.ward W hu hw] with s hd he
  obtain ⟨_,D⟩ := hd
  exact (ward_iff D).mp he.choose_spec

end ChargeLimit.Physical.Moment
