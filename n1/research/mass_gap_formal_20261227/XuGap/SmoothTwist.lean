import XuGap.TwistedJacobi
import XuGap.RemoteGraph

/-!
# Time derivatives of a twisted first variation

All bounds here are in the unscaled energy used to define the core.
Their constants play no role in the scaled small-ball inequality.
-/
noncomputable section
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {N Q G A : Module.End ℂ D}

structure BoundedTime (N A : Module.End ℂ D) where
  tower : ℕ → Module.End ℂ D
  base : tower 0 = A
  next : ∀ k x, N (tower k x) = tower k (N x) + tower (k+1) x
  estimate : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖tower k x‖ ≤ C * ‖x‖

def OrderOne (N Q : Module.End ℂ D) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Q x‖ ≤ C * ‖N x‖

theorem BoundedTime.diff_order (a : BoundedTime N A) (hn : ∀ x, ‖x‖ ≤ ‖N x‖)
    (hq : OrderOne N Q) (k : ℕ) : OrderOne N (oddDiff Q (a.tower k)) := by
  obtain ⟨C,hc,ec⟩ := hq
  obtain ⟨B,hb,eb⟩ := a.estimate k
  obtain ⟨J,hj,ej⟩ := a.estimate (k+1)
  refine ⟨C*(B+J)+B*C,by positivity,fun x => ?_⟩
  have h : ‖N (a.tower k x)‖ ≤ (B+J) * ‖N x‖ := by
    rw [a.next,add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (eb _) ((ej _).trans (mul_le_mul_of_nonneg_left (hn x) hj)))
  rw [oddDiff_apply,add_mul,mul_assoc,mul_assoc B C]
  exact (norm_sub_le _ _).trans
    (add_le_add ((ec _).trans (mul_le_mul_of_nonneg_left h hc))
      ((eb _).trans (mul_le_mul_of_nonneg_left (ec x) hb)))

theorem twist_next (a : BoundedTime N A) (hq : Commute N Q)
    (hg : Commute N G) (k : ℕ) (x : D) :
    N (twist G Q (a.tower k) x) =
    twist G Q (a.tower k) (N x) + twist G Q (a.tower (k+1)) x := by
  have eq : ∀ x, N (Q x) = Q (N x) := fun x => LinearMap.congr_fun hq.eq x
  have eg : ∀ x, N (G x) = G (N x) := fun x => LinearMap.congr_fun hg.eq x
  simp only [twist,Module.End.mul_apply,oddDiff_apply,eg,map_sub,eq,a.next,map_add]
  abel

def BoundedTime.regular [CompleteSpace H] (a : BoundedTime N A) (g : Grading D)
    (hn : ∀ x, ‖x‖ ≤ ‖N x‖) (hq : OrderOne N Q)
    (hQ : Commute N Q) (hg : Commute N g.core) : TimeRegular N (twist g.core Q A) where
  tower k := twist g.core Q (a.tower k)
  base := by rw [a.base]
  next := twist_next a hQ hg
  estimate k := by
    obtain ⟨c,hc,ec⟩ := a.diff_order hn hq k
    refine ⟨c,hc,fun x => ?_⟩
    rw [twist,Module.End.mul_apply,g.core_norm]
    exact ec x

variable [CompleteSpace H] {M : Set (CoreField D)} {B : H →L[ℂ] H} {b : Module.End ℂ D}

/-- Locality with the generating fields and their first variations.
Only the observations themselves are assumed even and local here. -/
def CommutesWithWard (g : Grading D) (M : Set (CoreField D)) (Q A : Module.End ℂ D) : Prop :=
  ∀ F ∈ M, ∃ p, F.Homogeneous g p ∧ Commute A F.act ∧ Commute A (gradedDiff Q F.act p)

theorem first_variation_local (p : RegularCuts N) (d : Dense (D : Set H))
    (g : Grading D) (hg : Commute N g.core) (hq : Q.IsSymmetric)
    (ho : Q * g.core = -(g.core * Q)) (hQ : Commute N Q) (hc : OrderOne N Q)
    (he : Commute A g.core) (ha : A.IsSymmetric) (a : BoundedTime N A)
    (hw : CommutesWithWard g M Q A) (hb : ∀ F ∈ M, F.Polynomial N)
    (hB : Observed d M B) (hs : ∀ x : D, B x = b x) (hbg : Commute b g.core) :
    Commute (oddDiff Q A) b := by
  refine twist_remove g.involutive hbg ?_
  refine p.observed d (a.regular g p.increasing hc hQ hg)
    (twist_symmetric g.symmetric hq ha ho he) ?_ hb hB b hs
  intro F hf
  obtain ⟨c,h,h₁,h₂⟩ := hw F hf
  exact graded_twist_commutes c (CoreField.parity_map h) h₁ h₂

#print axioms XuGap.BoundedTime.diff_order
#print axioms XuGap.twist_next
#print axioms XuGap.first_variation_local

end XuGap
