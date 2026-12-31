import ChargeLimit.WardUnit

/-! Two tests replace all the elementary word equations.
An improving current may be used, with the same limiting rows. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered GNS Heat Physical
variable {D : Type} [AddCommGroup D] [Module ℂ D] {G : Entries D}
variable {S : ℝ → Three → D → D} {J : Carrier G} {U : Evolution J S}
variable {A : Rows U.flow} {V : UnitEnd U.flow} {B : TestFamily}
variable {L : Regulators} {z y w : ℂ} {C : ℕ → Coefficients}
open Reconstruction Coordinates

def Quiet (B : TestFamily) (L : Regulators) (z y : ℂ) :=
  ∃ C : ℕ → Coefficients, Approaches C (euclideanRows z y) ∧
    ∃ hc : IsCutoff L.c, Small B L hc C

theorem quiet_iff (B : TestFamily) (h : BoundedLimit L) (z y : ℂ) :
    Quiet B L z y ↔ OnWords L.table z y := by
  constructor
  · rintro ⟨C,he,_,hv⟩
    exact (word_test B h he).mp hv
  intro hc
  have he : Approaches (fun _ => euclideanRows z y) (euclideanRows z y) :=
    fun _ _ _ => tendsto_const_nhds
  exact ⟨_,he,h.converges.cutoff,(word_test B h he).mpr hc⟩

theorem first_iff (ha : Reflected A) (h : Match L A V) :
    Bridge.First A V B z y w ↔
      w ≠ 0 ∧ Quiet B L z y ∧ BilinearTest A V B z y w := by
  rw [quiet_iff B h.bounded]
  constructor
  · intro hf
    refine ⟨hf.nonzero,(promote B h.bounded z y).mp ?_,
      fun n f b => hf.equations ⟨n,f,.single 0 b⟩ trivial []⟩
    intro n f α
    exact (empty_link (B:=B) ha h z y w ⟨n,f,.div α.val⟩).mp
      (hf.equations ⟨n,f,.div α.val⟩ trivial [])
  rintro ⟨hn,hc,hb⟩
  refine ⟨hn,?_⟩
  rintro ⟨n,f,s⟩ he
  apply (empty_iff ha h z y w _).mp
  cases s with
  | div α => exact (empty_link (B:=B) ha h z y w ⟨n,f,.div α⟩).mpr (hc α f [])
  | single a b => exact unit_all ha h hb hc n f a b
  | mixed | pure => exact False.elim he

end ChargeLimit.LatticeWard
