import ChargeLimit.OneFieldInvisible
import ChargeLimit.OneFieldScalarLimit

/-! A six-entry test at all tolerances forces an exact solution. The compactness proof only uses determination at the two right-side scales zero and one. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

variable {s : Finset (Clause B × T.domain)}

def Determines (V : Kinematics T) (s : Finset (Clause B × T.domain)) :=
  ∀ z y w t, (∀ q ∈ s, formula V q z y w t = 0) ↔ ∀ q : Clause B × T.domain, formula V q z y w t = 0

lemma inactive (hs : Single W) (hd : Determines (kinBase W) s) :
    Escape.Inactive (selected (kinBase W) s) 0 := by
  intro x u he hx hu a c
  have hz : Null (kinBase W) B u := by
    apply (hd (u 0) (u 1) (u 2) 0).mp
    intro q hq
    exact (shape (kinBase W) q).at_zero (tendsto_pi_nhds.mp he ⟨q,hq⟩) hx hu
  exact funext fun q => invisible a u hs hz c q.val

lemma attain (hs : Single W) (h : Approx B (vacuumNumber (kinBase W))) :
    ∃ z y w : ℂ, ∀ c : Clause B, read (vacuumNumber (kinBase W)) z y w c = 0 := by
  obtain ⟨s,hn,hd⟩ := Monomials.six (shape (B:=B) (kinBase W))
  obtain ⟨x,hx⟩ := h.selected W s hn
  have hc : Continuous (selected (kinBase W) s) :=
    continuous_pi fun q => (shape (kinBase W) q.val).at_one
  obtain ⟨u,hu⟩ := Escape.attain hc (inactive hs hd) hx
  refine ⟨u 0,u 1,u 2,fun c => (read_zero W c).mpr fun v => ?_⟩
  exact (hd _ _ _ 1).mp (fun i hi => congrFun hu ⟨i,hi⟩) (c,v)

theorem unbounded_iff (hl : LocalMoments m) (B : TestFamily) :
    Approx B m ↔ ∃ z y w : ℂ, ∀ c : Clause B, read m z y w c = 0 := by
  constructor
  · intro h
    have hu := h.energy hl
    obtain ⟨T,W,_,he⟩ := model hl
    rw [← he] at h hu ⊢
    exact attain (hu.single W) h
  rintro ⟨_,_,_,h⟩
  exact approx_of_zero h

end ChargeLimit.OneField
