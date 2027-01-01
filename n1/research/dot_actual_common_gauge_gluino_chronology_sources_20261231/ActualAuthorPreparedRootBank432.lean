import ActualAuthorPreparedHistoryExists432
import ActualAuthorPreparedAssignmentRoots432

/-! One actual Prepared author History and all its original physical
assignment arrays, at every stage. Stage witness choice never chooses
a new History or changes an operation. -/
noncomputable section
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale
  YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.CF.Pastry YM.Tree Filter Finset
open scoped BigOperators

structure ActualHistoryAssignmentRootBank432
    {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k) where
  regular : (j : Fin (k+1)) → Hub (H.side j.val) →
    Finset (Dwell (H.side j.val)) → ℝ
  forced : (j : Fin (k+1)) → Force (H.side j.val) →
    Finset (Dwell (H.side j.val)) → ℝ
  regular_nonneg (j : Fin (k+1)) (i : Hub (H.side j.val)) (z : Finset (Dwell (H.side j.val))) : 0 ≤ regular j i z
  forced_nonneg (j : Fin (k+1)) (i : Force (H.side j.val)) (z : Finset (Dwell (H.side j.val))) : 0 ≤ forced j i z
  regular_signs (j : Fin (k+1)) (i : Hub (H.side j.val)) (U : Pane (H.side j.val)) :
    BedP (H.month.a j.val) U ((H.couplings j.val).interaction i) i (regular j i)
  forced_signs (j : Fin (k+1)) (i : Force (H.side j.val)) (U : Orbit (H.side j.val))
      (hU : pingS (H.month.a j.val).threshold (i.val.1.val.2 \ i.val.2) U.1)
      (z : Finset (Dwell (H.side j.val))) :
    Signs (H.month.a j.val) i.val.1.val.1
      (fun v : tangD (H.side j.val) =>
        crumb (((H.couplings j.val).large i)
          (RG.increment U.1 (openG (H.month.a j.val) i.val.2 v), U.2)).val z)
      (forced j i z)
  regular_root (j : Fin (k+1)) (x : Seat (H.side j.val)) :
    (∑ i : Hub (H.side j.val), if x = i.val.1 then
      (H.month.a j.val).mass i.val.2
        (∑ z : Finset (Dwell (H.side j.val)),
          tariff (H.month.a j.val) i.val.1 P.h z * regular j i z)
      else 0) ≤ P.smallness j.val / 1000
  forced_root (j : Fin (k+1)) (x : Seat (H.side j.val)) :
    (∑ i : Force (H.side j.val), if x ∈ i.val.1.val.2 then
      (H.month.a j.val).mass i.val.1.val.2
        (∑ z : Finset (Dwell (H.side j.val)),
          tariff (H.month.a j.val) i.val.1.val.1 P.h z * forced j i z)
      else 0) ≤ P.smallness j.val / 1000

theorem History.actualPreparedRootBank432
    {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k)
    (hp : H.steps.Prepared P.P P.delay) :
    Nonempty (ActualHistoryAssignmentRootBank432 H) := by
  classical
  choose R hRn hRs hRr using fun j : Fin (k+1) =>
    H.actualPreparedRegularAssignmentRoot432 hp j.val (Nat.le_of_lt_succ j.isLt)
  choose F hFn hFs hFr using fun j : Fin (k+1) =>
    H.actualPreparedForcedAssignmentRoot432 hp j.val (Nat.le_of_lt_succ j.isLt)
  exact ⟨⟨R,F,hRn,hFn,hRs,hFs,hRr,hFr⟩⟩

theorem actualPreparedRootBankExists432 (P : Setting) :
    ∃ (x₀ : ℝ) (E : Set ℝ), E.Countable ∧ P.genesis ≤ x₀ ∧
      ∀ x (h : P.genesis ≤ x), x₀ ≤ x → x ∉ E →
      ∃ m₀ : ℕ, ∀ M : ℕ+, m₀ ≤ M → ∀ k,
        ∃ H : History (P.withCoupling x h) (M*P.M) k,
          H.steps.Prepared P.P P.delay ∧ Nonempty (ActualHistoryAssignmentRootBank432 H) := by
  obtain ⟨x₀,E,hE,h₀,h⟩ := actualPreparedHistoryExists432 P
  refine ⟨x₀,E,hE,h₀,fun x hx h₁ h₂ => ?_⟩
  obtain ⟨m₀,hM⟩ := h x hx h₁ h₂
  refine ⟨m₀,fun M hM' k => ?_⟩
  obtain ⟨H,hp⟩ := hM M hM' k
  exact ⟨H,hp,H.actualPreparedRootBank432 hp⟩

end Paper
#print axioms Paper.actualPreparedRootBankExists432
