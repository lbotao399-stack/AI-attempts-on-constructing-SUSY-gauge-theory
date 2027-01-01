import TargetEnclosingTest.Axial

/-! The hook is read on the test side. The axial coefficient is kept inside the full tensor. The stress transpose is explicit. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def anti (T : I4 → I4 → I4 → Tst) (i j k : I4) : Tst :=
  (1/2:ℂ) • (T i j k - T j i k)

def trace (T : I4 → I4 → I4 → Tst) (j : I4) : Tst := ∑ i, T i j i

def project (T : I4 → I4 → I4 → Tst) (i j k : I4) : Tst :=
  let A := anti T
  A i j k - (1/3:ℂ) • (A i j k + A j k i + A k i j) -
    (1/3:ℂ) • (delta i k • trace A j - delta j k • trace A i)

theorem unchanged {T : I4 → I4 → I4 → Tst} (h : Hook T) : project T = T := by
  have a : anti T = T := by
    funext i j k
    unfold anti
    rw [h.1 j i k]
    module
  funext i j k
  simp only [project,a,h.2.1,trace,h.2.2,smul_zero,sub_zero]

-- These linear maps may already include an arbitrary fixed spectator product.
variable (Θ : I4 → I4 → Tst →ₗ[ℂ] ℂ) (R : I4 → Tst →ₗ[ℂ] ℂ)

/-- The original hook insertion with one negative derivative on the stress and
two transfers of derivatives on the axial term. The sign is arbitrary. -/
def reading (s : ℂ) (T : I4 → I4 → I4 → Tst) : ℂ :=
  - (∑ j, ∑ k, Θ j k (∑ i, d i (project T i j k))) -
    (3*s/8) * (∑ l, R l (axialTest (project T) l))

def stress (b : I4 → Tst) : ℂ := ∑ j, ∑ k, Θ k j (d k (b j))

theorem contract_reading (s : ℂ) (V : I4 → Tst)
    (sym : ∀ j k, Θ j k = Θ k j) :
    -reading Θ R s (C V) = stress Θ (w V) := by
  unfold reading
  rw [unchanged (is_hook V)]
  simp only [axial_zero,first_div,map_zero,Finset.sum_const_zero,mul_zero,sub_zero,neg_neg]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [sym j k]

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.anti
#print axioms TargetEnclosingTest.trace
#print axioms TargetEnclosingTest.project
#print axioms TargetEnclosingTest.unchanged
#print axioms TargetEnclosingTest.reading
#print axioms TargetEnclosingTest.stress
#print axioms TargetEnclosingTest.contract_reading
