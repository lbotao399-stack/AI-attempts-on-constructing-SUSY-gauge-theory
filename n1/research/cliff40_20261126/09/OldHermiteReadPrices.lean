import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Cliff40.OldHermiteReadPrices
open scoped BigOperators
set_option autoImplicit false

/-- The broad plateau can be deleted only BEFORE the whole real ticket is expanded. -/
theorem ticket_guard_remove {A : Type*} [CommRing A] (ticket guard payoff : A)
    (h : ticket ≠ 0 → guard=1) : ticket*guard*payoff=ticket*payoff := by
  by_cases ht : ticket=0
  · simp [ht]
  · simp [h ht]

/-- Exact kept-mask extraction of a compact path exponent, retaining its
    failed-keep correction (same mask for every occurrence). -/
theorem mask_exponential {A : Type*} [CommRing A] (E : A → A)
    (he : ∀ a b, E (a+b)=E a*E b) (h0 : E 0=1)
    (p : Prop) [Decidable p] (v : A) :
    (if p then E v else 1)= E v * (1+(if p then 0 else E (-v)-1)) := by
  by_cases hp : p
  · simp [hp]
  · simp only [hp,ite_false]
    have hm : E v*E (-v)=1 := by rw [← he,add_neg_cancel,h0]
    rw [show 1+(E (-v)-1)=E (-v) by ring,hm]

/-- All correction labels sharing a witness use one shared indicator. -/
theorem shared_mask_product {A ι : Type*} [CommRing A] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (good : Prop) [Decidable good] (w : ι → A) :
    (∏ i ∈ s, if good then 0 else w i) = if good then 0 else ∏ i ∈ s,w i := by
  by_cases h : good
  · simp [h, Nat.ne_of_gt hs.card_pos]
  · simp [h]

/-- A grouped correction with at least one marked hitting label carries
    its factor once, while all other selected labels retain their product. -/
theorem mark_subset_charge {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (p : ι → ℝ) (_hp : ∀ i,0≤p i) (r : ι) (hr : r∈S) :
    (∏ i ∈ S,p i)=p r*∏ i ∈ S.erase r,p i := by
  rw [← Finset.insert_erase hr,Finset.prod_insert (Finset.notMem_erase _ _)]; simp

/-- The two ordinary Gaussian projections add their shifts/variance exponents.
    Actual conditional expectation and analytic continuation are separate analytic lemmas. -/
theorem split_compensation {A : Type*} [CommRing A] (E : A → A)
    (he : ∀ a b,E (a+b)=E a*E b) (lin1 lin2 var1 var2 : A) :
    E (lin1+lin2-(var1+var2))=E (lin1-var1)*E (lin2-var2) := by
  rw [← he]; congr 1; ring

/-- Separate actual alarm fee can be absorbed by an independent fraction
    of the already purchased single-event log price. -/
theorem alarm_fee (cost paid : ℝ) (h : 2*cost≤paid) :
    Real.exp cost * Real.exp (-paid) ≤ Real.exp (-paid/2) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

/-- Fixed finite coordinate incidence carries a bounded multiplier, not a B⁴ collar. -/
theorem finite_read_fee (C n m : ℝ) (hC : 0≤C) (h : n≤m) :
    Real.exp (C*n) ≤ Real.exp (C*m) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hC)

#print axioms ticket_guard_remove
#print axioms mask_exponential
#print axioms shared_mask_product
#print axioms mark_subset_charge
#print axioms split_compensation
#print axioms alarm_fee
#print axioms finite_read_fee
end Cliff40.OldHermiteReadPrices
