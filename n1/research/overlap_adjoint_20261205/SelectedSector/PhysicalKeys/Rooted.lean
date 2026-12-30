import PhysicalKeys.Roster

/-! Assign the reserved positive cost to the enlarged individual support. Other input vertices have not yet been selected. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths OccupiedCover
variable {Ω Y I : Type} {N : ℕ} {α s q B R h η : ℝ} {d : I → ℕ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : ∀ i, Fin (d i) ↪ Fin N)

open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {a L m : ℕ} [NeZero m] [NeZero L] (root : I → Site (L*m)) (old : I → Finset (Site (L*m)))
    {U : Ω → ActualFiniteSU2OverlapU01.Config (L*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (L*m)}
    {Z : Y → ActualFiniteSU2OverlapU01.Site (L*m)} {D : letter A C k → chains (L*m)}

def paths {b : ℕ} [NeZero b] (D : letter A C k → chains b) (t : roster A C k key s q h) :=
  readChains A C k (key t.1) D (selection A C k key t)

def net {b : ℕ} [NeZero b] (D : letter A C k → chains b) (w : I → ℝ)
    (t : roster A C k key s q h) :=
  w t.1 * amount A C k key t / Real.exp (∑ i, ((paths A C k key D t i).size:ℝ))

theorem net_nonneg {b : ℕ} [NeZero b] (D : letter A C k → chains b) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : 0 ≤ s) (hh : 0 ≤ h) (t : roster A C k key s q h) :
    0 ≤ net A C k key D w t :=
  div_nonneg (mul_nonneg (hw _) (ticket_nonneg _ _ _ _ hs hh t.2)) (Real.exp_pos _).le

theorem net_exact (w : I → ℝ) (t : roster A C k key s q h) :
    Real.exp (span (fun t => old t.1) (paths A C k key D) a t) * net A C k key D w t =
      Real.exp (coverNumber a (old t.1)) * w t.1 * amount A C k key t := by
  rw [net,span,Nat.cast_add,Nat.cast_sum,Real.exp_add,mul_assoc, mul_div_cancel₀ _ (Real.exp_pos _).ne',
    mul_assoc]

variable [Fintype Y]
variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2))

include ha pr cap hs hb cut op p in
theorem root_budget (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber a (old i)) * w i * (widthCost s q 1 B/R^3)^(d i) ≤ η)
    (u : Site (L*m)) (v : Finset (roster A C k key (s/R^3) q h))
    (loc : ∀ t ∈ v, root t.1 = u) :
    ∑ t ∈ v, Real.exp (span (fun t => old t.1) (paths A C k key D) a t) *
      net A C k key D w t ≤ η := by
  let f := fun i => if root i = u then Real.exp (coverNumber a (old i)) * w i else 0
  have nn (i) : 0 ≤ f i := by unfold f; split; exact mul_nonneg (Real.exp_pos _).le (hw i); exact le_rfl
  have top (l : Finset I) : ∑ i ∈ l, f i * (widthCost s q 1 B/R^3)^(d i) ≤ η := by
    simp only [f,ite_mul,zero_mul,← Finset.sum_filter]
    exact pay u _ fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨sm,z⟩ := aggregate A C k key ha pr cap hs hb cut op p f nn top
  have nn' (t : roster A C k key (s/R^3) q h) : 0 ≤ amount A C k key t :=
    ticket_nonneg _ _ _ _ (div_nonneg hs (pow_nonneg pr.le 3)) ((pow_pos pr 3).trans_le cap).le t.2
  refine le_trans ?_ ((sm.sum_le_tsum v fun t _ => mul_nonneg (nn _) (nn' t)).trans z)
  refine Finset.sum_le_sum fun t ht => ?_
  rw [net_exact]
  simp only [f,if_pos (loc t ht),le_refl]

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.paths
#print axioms XuGap.PhysicalKeys.net
#print axioms XuGap.PhysicalKeys.net_nonneg
#print axioms XuGap.PhysicalKeys.net_exact
#print axioms XuGap.PhysicalKeys.root_budget
