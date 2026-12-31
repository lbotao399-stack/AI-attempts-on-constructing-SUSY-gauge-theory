import YM.CF.Dial.Beet
import ActualAuthorDoubledRouteHardTransport432

/-! Actual physical-profile numerical cloth and fire rebind on every
author raw doubled gauge stage. This does not replace the full ambient
raw support, the repair law, or the gauge StepData by another measure. -/
noncomputable section
set_option autoImplicit false
namespace YM.CF.Peaks
open YM Function Filter Lattice Laurent Bloch Next.Free Metric Lat Finset Branch Cube Tenant SU Rush Drapes Fir Tulip Fock
open scoped Matrix.Norms.L2Operator BigOperators Matrix
attribute [local instance] opCStarAlgebra

variable {N P : Side} (G : Ratio N P)

theorem actualAuthorTouchNode432 (ho : Odd G.count.val) (u : Bool)
    (i : Inta G) : ∃ y : Site P, touch G u i = node y := by
  cases u
  · refine ⟨isle G (i.1,0), ?_⟩
    have hz : lift (0 : Site G.count) = 0 := by funext a; simp [lift]
    have h := embed_node G ho i.1 (0 : Site G.count)
    simpa [touch,portico,hz] using h.symm
  · exact ⟨(blast G i).1,rfl⟩

def actualAuthorRunRetained432 (u v : Bool) (L : Side)
    (r t : St L) (k : Cover) : Cover :=
  L.val • k + (if v then lift t.1 else 0) - (if u then lift r.1 else 0)

theorem actualAuthorRunDouble432 (u v : Bool) (L : Side)
    (r t : St L) (k : Cover) (o : Order) :
    runD u v L r t k o = route 0 ((2:ℕ) • actualAuthorRunRetained432 u v L r t k) o := by
  cases u <;> cases v <;> simp [runD,traceU,actualAuthorRunRetained432,nsmul_add,nsmul_sub]

/-- Every actual ordered mixed endpoint path is an exact hard-link
transport on the physical profile, including the false (portico) end. -/
theorem actualAuthorDragPhysicalRead432 (ho : Odd G.count.val)
    (u v : Bool) (r t : St G.count) (k : Cover) (c : ℂ) (o : Order)
    (U U' : Nom N P) (h : links (N:=P) U.1 = links (N:=P) U'.1) :
    drag G u v r t k c o (unionP U) = drag G u v r t k c o (unionP U') := by
  unfold drag
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨y,hy⟩ := actualAuthorTouchNode432 G ho u (x,r)
  have ht : travel U.1 (touch G u (x,r)) (runD u v G.count r t k o) =
      travel U'.1 (touch G u (x,r)) (runD u v G.count r t k o) := by
    rw [hy,actualAuthorRunDouble432,
      actualAuthorHardRouteTransport432,actualAuthorHardRouteTransport432,h]
  simp only [unionP,track_pr,ht]

theorem actualAuthorMosaicPhysicalRead432 (ho : Odd G.count.val)
    (u v : Bool) (f : Track G.count) (U U' : Nom N P)
    (h : links (N:=P) U.1 = links (N:=P) U'.1) :
    mosaic G u v f (unionP U) = mosaic G u v f (unionP U') := by
  unfold mosaic douse
  apply congrArg (fun T : Op (Iota G) => (Fintype.card Lattice.Order:ℝ)⁻¹ • T)
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  exact tsum_congr (fun i => actualAuthorDragPhysicalRead432 G ho u v r t
    (names i) (f (names i) r t) o U U' h)

theorem actualAuthorClothPhysicalRead432 (ho : Odd G.count.val) (j : ℕ)
    (m : Male) (U U' : Nom N P) (h : links (N:=P) U.1 = links (N:=P) U'.1) :
    cloth j m G (unionP U) = cloth j m G (unionP U') := by
  unfold cloth
  dsimp only
  rw [actualAuthorMosaicPhysicalRead432 G ho true false _ U U' h]

theorem actualAuthorTicketPhysicalRead432 (ho : Odd G.count.val) (j : ℕ)
    (b : Bool) (m : Male) (U U' : Nom N P) (h : links (N:=P) U.1 = links (N:=P) U'.1) :
    ticketT (cloth j) b m G (unionP U) =
      ticketT (cloth j) b m G (unionP U') := by
  unfold ticketT
  rw [revI U,revI U',actualAuthorClothPhysicalRead432 G ho j m U U' h]

/-- Same input Fock wave, same actual normalized Dial.fire numerical
result. Its repaired field and raw probability law remain original. -/
theorem actualAuthorFirePhysicalRead432 (ho : Odd G.count.val) (j : ℕ)
    (m : Male) (U U' : Nom N P) (h : links (N:=P) U.1 = links (N:=P) U'.1)
    (v : Wave (Iota G)) :
    Dial.fire (cloth j) G m (unionP U) v =
      Dial.fire (cloth j) G m (unionP U') v := by
  unfold Dial.fire Dial.chargeA Dial.effectK
  rw [actualAuthorTicketPhysicalRead432 G ho j true m U U' h]

end YM.CF.Peaks
#print axioms YM.CF.Peaks.actualAuthorFirePhysicalRead432
