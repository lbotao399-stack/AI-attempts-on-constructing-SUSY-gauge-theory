import TargetEnclosingTest.Collar

/-! Formula (7) at a single translation. The spectator product is fixed when the enclosing test is chosen. No identity on a punctured configuration space is extended across a diagonal. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
def Separates (A : Finset J) (x : J → E4) (r : ℝ) (g : Tst) : Prop :=
  (∀ i ∈ A, ∀ y, dist y (x i) < r/8 → g y = 1) ∧
  (∀ j ∉ A, ∀ y, dist y (x j) < r/8 → g y = 0)

def Conserves (Θ : I4 → I4 → Tst →ₗ[ℂ] ℂ) (x : J → E4) (r : ℝ) : Prop :=
  ∀ b : I4 → Tst, (∀ j, HasCompactSupport (b j)) →
    (∀ j u y, dist y (x u) ≤ r/16 → y ∉ tsupport (b j)) → stress Θ b = 0

theorem separates {A : Finset J} {x : J → E4} {r : ℝ} (p : 0 < r) (s : Cross A x r) :
    Separates A x r (cutoff A x p) := by
  refine ⟨fun i b y l => inner p b l.le,?_⟩
  intro j b y l
  apply outer p
  intro i q
  have v := (s i q j b).trans (dist_triangle (x i) y (x j))
  rw [dist_comm (x i) y] at v
  linarith

variable (Θ : I4 → I4 → Tst →ₗ[ℂ] ℂ) (R : I4 → Tst →ₗ[ℂ] ℂ)
    {A : Finset J} {x : J → E4} {r : ℝ} (p : 0 < r) (a : I4 → ℂ)

theorem compact_difference (j : I4) :
    HasCompactSupport (w (potential A x p a) j - plateau A x p a j) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion (fun i : J => isCompact_closedBall (x i) (r/4)))
  intro y h
  by_contra b
  have u (i : J) (_ : i ∈ A) : r/4 < dist y (x i) :=
    lt_of_not_ge fun e => b (Set.mem_iUnion.mpr ⟨i,Metric.mem_closedBall.mpr e⟩)
  have f := zero_away p u
  apply h
  change w (potential A x p a) j y - a j * shape A x r y = 0
  rw [(flat_near p a f).value, f.self_of_nhds,sub_self]

theorem replace (s : Cross A x r) (q : Conserves Θ x r) :
    stress Θ (w (potential A x p a)) = stress Θ (plateau A x p a) := by
  have t := q (fun j => w (potential A x p a) j - plateau A x p a j)
    (compact_difference p a) (fun j u y h => agrees p a s ⟨u,by linarith⟩ j)
  simpa only [stress,map_sub,Finset.sum_sub_distrib,sub_eq_zero] using t

theorem enclosing (s : Cross A x r) (o : ℂ) (sym : ∀ j k, Θ j k = Θ k j)
    (q : Conserves Θ x r) {m : ℝ → ℂ} {t : ℝ}
    (ward : ∀ g : Tst, HasCompactSupport g → Separates A x r g →
      HasDerivAt m (∑ j, ∑ k, Θ k j (a j • d k g)) t) :
    HasDerivAt m (-reading Θ R o (tensor A x p a)) t := by
  unfold tensor
  rw [contract_reading Θ R o _ sym,replace Θ p a s q]
  simpa only [stress,plateau,map_smul] using ward (cutoff A x p) (compact_shape A x p) (separates p s)

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Separates
#print axioms TargetEnclosingTest.Conserves
#print axioms TargetEnclosingTest.separates
#print axioms TargetEnclosingTest.compact_difference
#print axioms TargetEnclosingTest.replace
#print axioms TargetEnclosingTest.enclosing
