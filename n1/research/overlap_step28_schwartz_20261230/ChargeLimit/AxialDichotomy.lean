import ChargeLimit.AxialOrbits

/-! Under the stated vacuum generator hypothesis the chiral
alternative is forced. There is either a single sector, or a pair
of distinct sectors with equal weights and opposite odd readings. -/
noncomputable section
open Paper
namespace ChargeLimit.GNS
open Physical Ordered
variable {m : Word → ℂ} {k : ℕ}

namespace Split
variable (A : Split m k)

def Single : Prop := A.n = 1 ∧ ∀ i, A.p i = 1 ∧ A.M i = m

def Broken : Prop :=
  A.n = 2 ∧ ∃ i j : Fin A.n, i ≠ j ∧ A.p i = 1/2 ∧ A.p j = 1/2 ∧
    (∃ w : Word, CompactWord w ∧ OddProduct w ∧ A.M i w ≠ 0) ∧
    ∀ w : Word, OddProduct w → A.M j w = - A.M i w

lemma single_of_subsingleton (h : ∀ i j : Fin A.n, i = j) : A.Single := by
  have hs : Nonempty (Fin A.n) := by
    by_contra! e
    have g := A.total
    simp at g
  obtain ⟨i⟩ := hs
  have hu (j : Fin A.n) : Finset.univ = {j} := by
    ext t
    simp only [Finset.mem_univ,Finset.mem_singleton,h t j]
  have hp (j : Fin A.n) : A.p j = 1 := by simpa only [hu j,Finset.sum_singleton] using A.total
  refine ⟨by simpa using congrArg Finset.card (hu i),fun j => ⟨hp j,?_⟩⟩
  funext w
  simpa only [hu j,Finset.sum_singleton,hp,Complex.ofReal_one,one_mul] using (A.mean w).symm

theorem dichotomy (hf : AxialFrame m) (hz : AxialZeros m) : A.Single ∨ A.Broken := by
  by_cases he : ∀ i j : Fin A.n, i = j
  · exact Or.inl (A.single_of_subsingleton he)
  push Not at he
  obtain ⟨i,j,hne⟩ := he
  obtain ⟨hu,w,hw,ho,hn,hj⟩ := A.cover hf hz hne
  have hsum : A.p i + A.p j = 1 := by
    simpa only [hu,Finset.sum_pair hne] using A.total
  have hodd (u : Word) (ho : OddProduct u) :
      (A.p i:ℂ) * A.M i u + (A.p j:ℂ) * A.M j u = 0 := by
    simpa only [hu,Finset.sum_pair hne,hz u ho] using (A.mean u).symm
  have heq : (A.p i:ℂ) = (A.p j:ℂ) := by
    apply mul_right_cancel₀ hn
    have e := hodd w ho
    rw [hj,mul_neg,← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e
  have eq : A.p i = A.p j := by exact_mod_cast heq
  have hn₂ := congrArg Finset.card hu
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_pair hne] at hn₂
  refine Or.inr ⟨hn₂,i,j,hne,by linarith,by linarith,⟨w,hw,ho,hn⟩,fun u hou => ?_⟩
  have e := hodd u hou
  rw [heq,← mul_add] at e
  have hp : (A.p j:ℂ) ≠ 0 := by exact_mod_cast (A.pos j).ne'
  exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp e).resolve_left hp)

end Split

theorem AxialFrame.rank_two (hf : AxialFrame m) (hz : AxialZeros m)
    (hm : SpectralMoments m) : RankAtMost m 2 := by
  obtain ⟨k,hk⟩ := hf.rank
  obtain ⟨A⟩ := hm.split hk
  apply A.rank_iff.mpr
  rcases A.dichotomy hf hz with he | he
  · rw [he.1]; decide
  exact he.1.le

end ChargeLimit.GNS
