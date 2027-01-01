import TargetEnclosingTest.Partials

/-! The actual Schwartz tests B, w, C of (5) in four Euclidean dimensions. The trace takes all four indices with a plus sign. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def delta (i j : I4) : ℂ := if i = j then 1 else 0

theorem delta_swap (i j : I4) : delta i j = delta j i := by simp [delta,eq_comm]

theorem contract (j : I4) (t : I4 → Tst) : (∑ i, delta i j • t i) = t j := by
  simp [delta,ite_smul]

variable (V : I4 → Tst)

def curl (i j : I4) := d i (V j) - d j (V i)

def w (j : I4) : Tst := ∑ i, d i (curl V i j)

def C (i j k : I4) : Tst :=
  (1/2 : ℂ) • ((3:ℂ) • d k (curl V i j) - delta i k • w V j + delta j k • w V i)

theorem skew (i j : I4) : curl V i j = -curl V j i := by simp [curl]

theorem bianchi (i j k : I4) :
    d k (curl V i j) = d i (curl V k j) - d j (curl V k i) := by
  simp only [curl,map_sub]
  rw [commute k i,commute k j,commute i j]
  abel

def Hook (T : I4 → I4 → I4 → Tst) : Prop :=
  (∀ i j k, T i j k = - T j i k) ∧
  (∀ i j k, T i j k + T j k i + T k i j = 0) ∧
  (∀ j, ∑ i, T i j i = 0)

theorem is_hook : Hook (C V) := by
  refine ⟨?_,?_,?_⟩
  · intro i j k
    unfold C
    rw [skew V i j,map_neg]
    module
  · intro i j k
    unfold C
    rw [bianchi V i j k,skew V k j,map_neg,delta_swap j i,
      delta_swap k i,delta_swap k j]
    module
  intro j
  have a : (∑ i : I4, delta i i • w V j) = (4:ℂ) • w V j := by
    simp only [delta,if_true,one_smul,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    module
  have b : (∑ i, delta j i • w V i) = w V j := by simp [delta,ite_smul]
  unfold C
  rw [← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.smul_sum,a,b]
  change (1/2:ℂ) • ((3:ℂ) • w V j - (4:ℂ) • w V j + w V j) = 0
  module

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.delta
#print axioms TargetEnclosingTest.delta_swap
#print axioms TargetEnclosingTest.contract
#print axioms TargetEnclosingTest.curl
#print axioms TargetEnclosingTest.w
#print axioms TargetEnclosingTest.C
#print axioms TargetEnclosingTest.skew
#print axioms TargetEnclosingTest.bianchi
#print axioms TargetEnclosingTest.Hook
#print axioms TargetEnclosingTest.is_hook
