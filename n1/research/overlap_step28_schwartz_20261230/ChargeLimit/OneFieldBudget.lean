import ChargeLimit.OneFieldClause

/-! At most six entries suffice, even when the clock and the mixed one-field law must both be tested. Selection is allowed to depend on the full list. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Monomials Realization

lemma matrix_test (W : SectorBase T) (i : B.Insertion) :
    Ward.error B (vacuumNumber (kinBase W)) z y w i [] = 0 ↔
      ∀ u : T.domain, residual u (vacuum (kinBase W)) i.1 i.2.1 z y w 1 i.2.2 = 0 := by
  refine (Ward.square_zero (z:=z) (y:=y) (w:=w) W i.1 i.2.1 i.2.2 []).trans ?_
  have hf := Physical.supported.compact (B.inside i.1 i.2.1.property)
  simp only [Moment.operator_value W _ _ i.1 hf,element]
  change Moment.operator i.1 i.2.1 z y w 1 i.2.2 T (vacuum (kinBase W)) = 0 ↔ _
  constructor
  · intro h u
    rw [h,Submodule.coe_zero,inner_zero_right]
  exact fun h => Subtype.ext (inner_self_eq_zero.mp (h _))

lemma read_zero (W : SectorBase T) (c : Clause B) :
    read (vacuumNumber (kinBase W)) z y w c = 0 ↔
      ∀ u : T.domain, formula (kinBase W) (c,u) z y w 1 = 0 := by
  rcases c with _|i|q
  · exact ⟨fun h _ => h,fun h => h 0⟩
  · exact Complex.ofReal_eq_zero.trans (matrix_test W i)
  · exact ⟨fun h _ => h,fun h => h 0⟩

theorem budget (B : TestFamily) (hl : LocalMoments m) :
    ∃ S : Finset (Clause B), S.card ≤ 6 ∧ ∀ z y w,
      (∀ c ∈ S, read m z y w c = 0) ↔ ∀ c : Clause B, read m z y w c = 0 := by
  classical
  obtain ⟨T,W,_,he⟩ := model hl
  rw [← he]
  obtain ⟨s,hs,h⟩ := Monomials.six (shape (B:=B) (kinBase W))
  refine ⟨s.image Prod.fst,Finset.card_image_le.trans hs,
    fun z y w => ⟨fun ha c => ?_,fun ha c _ => ha c⟩⟩
  apply (read_zero W c).mpr
  intro u
  refine (h z y w 1).mp ?_ (c,u)
  rintro ⟨d,v⟩ hv
  exact (read_zero W d).mp (ha _ (Finset.mem_image_of_mem _ hv)) v

abbrev Small (B : TestFamily) := {S : Finset (Clause B) // S.card ≤ 6}

def Satisfiable (B : TestFamily) (m : Word → ℂ) :=
  ∀ S : Small B, ∃ z y w : ℂ, w ≠ 0 ∧ ∀ c ∈ S.val, read m z y w c = 0

theorem feasible (B : TestFamily) (hl : LocalMoments m) :
    Satisfiable B m ↔ ∃ z y w, Algebra B m z y w := by
  constructor
  · intro h
    obtain ⟨S,hs,he⟩ := budget B hl
    obtain ⟨z,y,w,hw,hz⟩ := h ⟨S,hs⟩
    exact ⟨z,y,w,all_iff.mp ⟨hw,(he z y w).mp hz⟩⟩
  rintro ⟨z,y,w,ha⟩ S
  obtain ⟨hw,he⟩ := all_iff.mpr ha
  exact ⟨z,y,w,hw,fun c _ => he c⟩

end ChargeLimit.OneField
