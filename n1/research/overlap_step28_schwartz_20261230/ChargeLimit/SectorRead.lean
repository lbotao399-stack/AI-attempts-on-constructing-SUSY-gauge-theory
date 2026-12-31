import ChargeLimit.Measurements

/-! For a single sector, the ordered tests are equivalent to the
Ward laws. No normal-family assumption is needed. The result is
also valid for disintegrated data without bounds across sectors. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical
variable (B : TestFamily) {R : QuantumTheory}

lemma own_table (R : QuantumTheory) (k : ℕ) :
    Averages (Measure.dirac ()) (fun _ => R) (sector R) k := by
  intro l f _
  exact ⟨integrable_const _,by simp [sector]⟩

lemma unit_law (W : IsWightman R) (hi : Interacting R) :
    ∀ᵐ s ∂Measure.dirac (), IsWightman ((fun _ : Unit => R) s) ∧
      Interacting ((fun _ : Unit => R) s) := Eventually.of_forall fun _ => ⟨W,hi⟩

theorem sector_zero (W : IsWightman R) (hi : Interacting R) (x : Fit) :
    zero B (measurements B (sector R)) x ↔ WardData (kin W) (x 0) (x 1) (x 2) := by
  have hw := unit_law W hi
  have hc : Controlled (Measure.dirac ()) (fun _ => R) 6 :=
    (FiniteSectors.of_finite (Measure.dirac ()) (fun _ => R)).controlled
      (hw.mono fun _ => And.left) 6
  rw [exact_iff B (T:=fun _ => R) hw (fun {_} _ => own_table R _) hc x]
  refine ⟨fun h => ?_,fun h => Eventually.of_forall fun _ => ⟨W,hi,h⟩⟩
  obtain ⟨_,_,_,h'⟩ := h.exists
  exact h'

theorem sector_iff (W : IsWightman R) (hi : Interacting R) :
    Passes B (measurements B (sector R)) ↔ ∃ z y w, WardData (kin W) z y w := by
  have hw := unit_law W hi
  have hc : Controlled (Measure.dirac ()) (fun _ => R) 6 :=
    (FiniteSectors.of_finite (Measure.dirac ()) (fun _ => R)).controlled
      (hw.mono fun _ => And.left) 6
  rw [common_iff B (T:=fun _ => R) hw (fun {_} _ => own_table R _) hc]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,_,_,hd⟩ := h.exists
    exact ⟨x 0,x 1,x 2,hd⟩
  · rintro ⟨z,y,w,hd⟩
    exact ⟨![z,y,w],Eventually.of_forall fun _ => ⟨W,hi,hd⟩⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

def SectorTests (P : Measure S) (T : S → QuantumTheory) : Prop :=
  ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s) ∧ Passes B (measurements B (sector (T s)))

theorem sector_tests_iff : SectorTests B P T ↔ AverageTests P T := by
  constructor
  · intro h
    refine ⟨fun _ => 0,integrable_zero _ _ _,by simp,?_⟩
    filter_upwards [h] with s hs
    obtain ⟨W,hi,hp⟩ := hs
    obtain ⟨z,y,w,hd⟩ := (sector_iff B W hi).mp hp
    exact (bounded_iff _).mpr ⟨z,y,w,W,hi,hd⟩
  · intro h
    filter_upwards [h.zero] with s hs
    obtain ⟨z,y,w,W,hi,hd⟩ := (bounded_iff _).mp hs
    exact ⟨W,hi,(sector_iff B W hi).mpr ⟨z,y,w,hd⟩⟩

def SectorConstruction : Prop := ConstructionWith (fun {_} [_] => SectorTests B)

theorem sector_construction_iff : Paper.SuperYangMills ↔ SectorConstruction B := by
  rw [construction_iff]
  constructor
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,(sector_tests_iff B).mpr hs,hl⟩
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    exact ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,(sector_tests_iff B).mp hs,hl⟩

end ChargeLimit.Ordered
