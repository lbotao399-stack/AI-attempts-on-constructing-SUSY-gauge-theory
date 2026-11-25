-- SPDX-License-Identifier: Apache-2.0
import YM.UVExtension.Oasis.Flora

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Labels YM.Source YM.UVExtension

private theorem choose_vacuous {X : Type*} {P : X → Prop} (h : ∃ x, P x)
    (x : X) (all : ∀ y, P y) : h.choose = (show ∃ _ : X, True from ⟨x,trivial⟩).choose := by
  have same : P = fun _ => True := funext fun y => propext ⟨fun _ => trivial,fun _ => all y⟩
  subst P
  rfl

/-- Below the fitting depth, every published Floral record chooses from a
    tautological predicate on the entire transfer type. -/
theorem floral_padding {G : Gauge} {hG : G.Simple} {C : Family G}
    (floral : Oasis.Floral (hG := hG) C) (d N p : ℕ) (early : N < C.ref d) :
    C.factory d N p = (show ∃ _ : TransferData (C.labels.level d) C.path N p, True
      from ⟨C.factory d N p,trivial⟩).choose := by
  obtain ⟨M,P,A,R,S,T,t,K,w,Q,L,_,rfl,_⟩ := floral
  change (Mast.Cellar.launch (Mast.roseA S) L d N p).choose = _
  refine choose_vacuous (Mast.Cellar.launch (Mast.roseA S) L d N p)
    ((Mast.Cellar.yard (Mast.roseA S) L).factory d N p) ?_
  intro Y fit
  exact False.elim ((Nat.not_le.mpr early) fit)

/-- A second literal constraint on the family record. The source's real
    trajectory fills the inverse coupling by zero beyond the lattice cutoff. -/
theorem floral_beta_above_cutoff {G : Gauge} {hG : G.Simple} {C : Family G}
    (floral : Oasis.Floral (hG := hG) C) (N p m : ℕ) (above : N < m) :
    C.path.β N p m = 0 := by
  obtain ⟨M,P,A,R,S,T,t,K,w,Q,L,_,rfl,_⟩ := floral
  change (S.realBeat 0 N p m).beta = 0
  change Spire.Fitted.faceV (R := R) _ m = 0
  exact dif_neg (Nat.not_le.mpr above)

/-- Above the fitting depth, equality of all entries already determines both
    transfer records because each reads its terminal map at the reference level. -/
theorem based_entries_injective {G : Gauge} {d N p r : ℕ} {F : Frame G d}
    {H : History G} {A : Hol G} {s : SectionData F} {U V : TransferData F H N p}
    (hU : U.Based A s r) (hV : V.Based A s r) (same : U.entries = V.entries) : U = V := by
  have terminal : U.terminal = V.terminal := by
    ext v
    rw [← hU.reads v,← hV.reads v,same]
  cases U
  cases V
  cases same
  cases terminal
  rfl

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.floral_padding
#print axioms OctoberRecovery.Sharp.floral_beta_above_cutoff
#print axioms OctoberRecovery.Sharp.based_entries_injective
