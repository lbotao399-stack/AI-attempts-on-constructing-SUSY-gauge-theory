import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Separately re-proved actual matching cancellation for the archived
4.19 full-incident receiver. This is NOT a reconstruction of unavailable
OriginalMarkedJoinedMatchingPrice944 bytes. Each literal send names one
actual later selected acceptor, and the occupied send/accept strata are
paired by an actual bijection. No equality of cardinalities assumed. -/
namespace XuGap.MagneticGrid
noncomputable section
inductive ActualJoinedDecoration432 (K : Type)
  | openSlot
  | send (target : K)
  | accept

def actualJoinedSender432 {S K : Type} (D : S → ActualJoinedDecoration432 K) :=
  {s : S // ∃ k, D s = .send k}

def actualJoinedAcceptor432 {S K : Type} (D : S → ActualJoinedDecoration432 K) :=
  {s : S // D s = .accept}

/-- Genuine ordered matching witness on original embedded slot keys. -/
def actualJoinedDecorationValid432 {S K : Type} [LT K] (key : S ↪ K)
    (D : S → ActualJoinedDecoration432 K) : Prop :=
  ∃ e : actualJoinedSender432 D ≃ actualJoinedAcceptor432 D,
    ∀ s, D s.1 = .send (key (e s).1) ∧ key s.1 < key (e s).1

/-- A physical matching is certified by its actual send target and
exactly one actual incoming send at every acceptor. The bijection is
constructed from these local incidence conditions. -/
theorem actualJoinedValidOfIncidence432 {S K : Type} [LT K]
    (key : S ↪ K) (D : S → ActualJoinedDecoration432 K)
    (hTarget : ∀ s : actualJoinedSender432 D,
      ∃ a : actualJoinedAcceptor432 D,
        D s.1 = .send (key a.1) ∧ key s.1 < key a.1)
    (hUnique : ∀ a : actualJoinedAcceptor432 D,
      ∃! s : actualJoinedSender432 D, D s.1 = .send (key a.1)) :
    actualJoinedDecorationValid432 key D := by
  classical
  let f : actualJoinedSender432 D → actualJoinedAcceptor432 D := fun s =>
    Classical.choose (hTarget s)
  have hf(s : actualJoinedSender432 D) :
      D s.1 = .send (key (f s).1) ∧ key s.1 < key (f s).1 :=
    Classical.choose_spec (hTarget s)
  have hinj : Function.Injective f := by
    intro s t hst
    obtain ⟨z,hz,hzuniq⟩ := hUnique (f s)
    have hs := hzuniq s (hf s).1
    have ht := hzuniq t (by simpa only [hst] using (hf t).1)
    exact hs.trans ht.symm
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨s,hs,_⟩ := hUnique a
    refine ⟨s,?_⟩
    have hh : ActualJoinedDecoration432.send (key (f s).1) =
        ActualJoinedDecoration432.send (key a.1) := (hf s).1.symm.trans hs
    exact Subtype.ext (key.injective (ActualJoinedDecoration432.send.inj hh))
  let e := Equiv.ofBijective f ⟨hinj,hsurj⟩
  exact ⟨e,fun s=>hf s⟩

/-- Original sender/acceptor scaling cancels on an actual valid matching,
using its own literal target-key preserving equivalence. -/
theorem actualJoinedMatchingPriceCancel432 {S K : Type} [LT K]
    (key : S ↪ K) (D : S → ActualJoinedDecoration432 K)
    [Fintype (actualJoinedSender432 D)] [Fintype (actualJoinedAcceptor432 D)]
    (h : actualJoinedDecorationValid432 key D) (u : ℝ) (hu : u ≠ 0) :
    u ^ Fintype.card (actualJoinedAcceptor432 D) /
      u ^ Fintype.card (actualJoinedSender432 D) = 1 := by
  obtain ⟨e,_⟩ := h
  rw [Fintype.card_congr e]
  exact div_self (pow_ne_zero _ hu)
end
end XuGap.MagneticGrid
#print axioms XuGap.MagneticGrid.actualJoinedMatchingPriceCancel432
#print axioms XuGap.MagneticGrid.actualJoinedValidOfIncidence432
