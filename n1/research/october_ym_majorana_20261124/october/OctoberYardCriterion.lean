-- SPDX-License-Identifier: Apache-2.0
import YM.UVExtension.Mast.Rig

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Labels YM.Source YM.UVExtension YM.PhysicalNext.Repeat

universe z

open YM.Next.Foundations

private def choiceOnTrue {X : Type*} (x : X) :=
  (show ∃ _ : X, True from ⟨x,trivial⟩).choose

private theorem choose_all {X : Type*} {P : X → Prop} (h : ∃ x, P x) (all : ∀ x, P x) :
    h.choose = choiceOnTrue h.choose := by
  have same : P = fun _ => True := funext fun x => propext ⟨fun _ => trivial,fun _ => all x⟩
  subst P
  rfl

private theorem literal_factory {G : Gauge} {C D : Family G} (same : C = D) (d N p : ℕ) :
    HEq (C.factory d N p) (D.factory d N p) := by
  cases same
  rfl

private theorem entries_of_same {G : Gauge} {d N p : ℕ} {F : Frame G d} {H J : History G}
    (history : H = J) {U : TransferData F H N p} {V : TransferData F J N p} (same : HEq U V) :
    HEq U.entries V.entries := by
  subst J
  cases same
  rfl

private theorem canonical_of_same {X Y : Type z} {u : X} {v : Y} (same : HEq u v)
    (hv : v = choiceOnTrue v) : u = choiceOnTrue u := by
  cases same
  exact hv

private theorem canonical_same {X Y : Type z} (types : X = Y) (u : X) (v : Y)
    (hu : u = choiceOnTrue u) (hv : v = choiceOnTrue v) : HEq u v := by
  cases types
  exact heq_of_eq (hu.trans hv.symm)

private theorem admitted_same {G : Gauge} {d N p r : ℕ} {F : Frame G d} {H J : History G}
    (history : H = J) {U : TransferData F H N p} {V : TransferData F J N p}
    {A : Hol G} {s : SectionData F} (hU : U.Based A s r) (hV : V.Based A s r)
    (entries : HEq U.entries V.entries) : HEq U V := by
  subst J
  have same := eq_of_heq entries
  have terminal : U.terminal = V.terminal := by
    ext z
    rw [← hU.reads z,← hV.reads z,same]
  cases U
  cases V
  cases same
  cases terminal
  rfl

private theorem family_of_transfers {G : Gauge} {H J : History G} (A : Hol G) (B : Frames G)
    (s : ∀ d, SectionData (B.level d)) (t : ℕ → ℕ)
    (u : ∀ d N p, TransferData (B.level d) H N p) (v : ∀ d N p, TransferData (B.level d) J N p)
    (history : H = J) (same : ∀ d N p, HEq (u d N p) (v d N p)) :
    Family.mk H A B s t u = Family.mk J A B s t v := by
  subst J
  have eq : u = v := funext fun d => funext fun N => funext fun p => eq_of_heq (same d N p)
  rw [eq]

/-- Equality with the original yard at any supplied family of fitted real
    offsets reduces exactly to the admitted entries and the below-reference
    choices once the two histories and the original register data agree. -/
theorem family_eq_yard_iff {G : Gauge} {X : Org.Metals G} {D : RG.Supply.Rolls X.p}
    {A : Org.Alloy X D} {R : Roost.Factor A} {hG : G.Simple}
    {c : ℕ → ℝ} {w : Bid.Worth} {Q : Legato.Bandage R c w} {t : ℕ → ℕ}
    (S : Spire.Uses R hG) (v : Orchard.Keys S) (L : Mast.Cellar S t Q)
    (H : History G) (u : ∀ d N p, TransferData ((frames G).level d) H N p)
    (history : H = Orchard.Path S v)
    (calibrated : ∀ d N p, t d ≤ N → (u d N p).Based (hol G) (localSection G d) (t d)) :
    Family.mk H (hol G) (frames G) (localSection G) t u = Mast.Cellar.yard v L ↔
      (∀ d N p, t d ≤ N → HEq (u d N p).entries (Mast.Cellar.gate v L d N p).entries) ∧
      (∀ d N p, N < t d → u d N p =
        (show ∃ _ : TransferData ((frames G).level d) H N p, True
          from ⟨u d N p,trivial⟩).choose) := by
  have below (d N p : ℕ) (early : N < t d) :
      Mast.Cellar.gate v L d N p = choiceOnTrue (Mast.Cellar.gate v L d N p) := by
    apply choose_all (Mast.Cellar.launch v L d N p)
    intro Y fit
    exact False.elim ((Nat.not_le.mpr early) fit)
  constructor
  · intro equal
    refine ⟨fun d N p _ => ?_,fun d N p early => ?_⟩
    · exact entries_of_same history (literal_factory equal d N p)
    exact canonical_of_same (literal_factory equal d N p) (below d N p early)
  rintro ⟨admitted,early⟩
  refine family_of_transfers _ _ _ _ u (Mast.Cellar.gate v L) history (fun d N p => ?_)
  by_cases fit : t d ≤ N
  · exact admitted_same history (calibrated d N p fit)
      (((Mast.Cellar.launch v L d N p).choose_spec fit).1) (admitted d N p fit)
  have smaller := Nat.lt_of_not_ge fit
  exact canonical_same (congrArg (fun K => TransferData ((frames G).level d) K N p) history)
    _ _ (early d N p smaller) (below d N p smaller)

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.family_eq_yard_iff
