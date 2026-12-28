import XuGap.SameLaw

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Append one link-dependent row and split off the last occurrence
-/

variable (r : XuGap.ActualU1FiniteRegulator)

def appendRow (q : XuGap.ActualU1FiniteSourceRequest r) (u : SourceRow r) :
    XuGap.ActualU1FiniteSourceRequest r :=
  ⟨q.degree+1,fun U => Fin.snoc (q.rows U) (u U)⟩

theorem append_domain (q : XuGap.ActualU1FiniteSourceRequest r) (u : SourceRow r)
    (hq : InDomain r q) (hu : Covered r u) : InDomain r (appendRow r q u) := by
  change ∀ j : Fin (q.degree+1), Covered r (fun U => Fin.snoc (α := fun _ : Fin (q.degree+1) => Test r.slots) (q.rows U) (u U) j)
  intro j
  induction j using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hu
  | cast i => simp only [Fin.snoc_castSucc]; exact hq i

theorem split_append (k : ℕ) (f : r.gaugeConfig → Fin (k+1) → r.slots → ℂ)
    (h : InDomain r ⟨k+1,f⟩) :
    ∃ q u, InDomain r q ∧ Covered r u ∧
      (⟨k+1,f⟩ : XuGap.ActualU1FiniteSourceRequest r) = appendRow r q u := by
  refine ⟨⟨k,fun U => Fin.init (f U)⟩,fun U => f U (Fin.last k),
    fun i => h i.castSucc,h (Fin.last k),?_⟩
  have d : f = (fun U => Fin.snoc (Fin.init (f U)) (f U (Fin.last k))) :=
    funext fun U => (Fin.snoc_init_self (f U)).symm
  exact congrArg (XuGap.ActualU1FiniteSourceRequest.mk (r := r) (k+1)) d

theorem covered_dot {u z : SourceRow r} (hu : Covered r u) (hz : Covered r z) :
    Covered r (fun U => z U ⬝ᵥ u U) := by
  obtain ⟨u',a,b⟩ := hu
  obtain ⟨z',c,d⟩ := hz
  refine ⟨fun U => z' U ⬝ᵥ u' U,?_,fun U t => by simp only [b U t,d U t]⟩
  apply continuous_finset_sum
  intro j _
  exact ((continuous_apply j).comp c).mul ((continuous_apply j).comp a)

#print axioms XuGap.OriginalMeasure.Occupied.append_domain
#print axioms XuGap.OriginalMeasure.Occupied.split_append
#print axioms XuGap.OriginalMeasure.Occupied.covered_dot

end XuGap.OriginalMeasure.Occupied
