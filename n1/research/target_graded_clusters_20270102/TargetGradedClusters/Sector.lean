import TargetGradedClusters.Small
import TargetEnclosingTest.Final

/-! The limits must be the signed products in this very table. Local laws are needed only for the chosen split and only on the crossing sublists. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {w : J → ℝ} {K L : ℝ} {F G : Table J}
variable [Fintype J]
open TargetEnclosingTest Filter Topology GoT
def Readings (x : J → E4) (a : Fin 4) (A : Finset J) (g c : ℝ)
    (M : ℕ) (L : ℝ) (w : J → ℝ) (F : Table J) : Prop :=
  ∀ S : Finset J, Crosses A S →
    ∃ u ∈ cut A S, ∃ T : ℝ → ℂ, T 0 = F S ∧
      Tendsto T atTop (𝓝 (splitValue p A F S)) ∧
      ∀ s : ℝ, 0 ≤ s → Laws T s (cut A S)
        (centers (cut A S) (subcenters x S) a u s) a (g+s) c
        ((L * ∏ i ∈ S, w i)/(g+s)^(5+M))

theorem translate (J : Type*) [LinearOrder J] [Fintype J] :
    ∃ c B : ℝ, 0 < c ∧ c ≤ 1/16 ∧ 0 ≤ B ∧
      ∀ (x : J → E4) (R : ℝ), Diameter x R →
        ∃ (a : Fin 4) (A : Finset J) (g : ℝ), 0 < g ∧ g = R / aspect J ∧ Split x g a A ∧
          ∀ (p : J → Bool) (F : Table J) (w : J → ℝ) (K L : ℝ) (M : ℕ),
            (∀ i, 0 ≤ w i) → 0 ≤ L → 0 < M → F ∅ = 1 → Pure p F → Bound w K F →
            Readings p x a A g c M L w F →
            ‖connected p F univ‖ ≤ constantLog J K * (B*L / M / g^M) * ∏ i, w i := by
  obtain ⟨c,B,d,u,b,z⟩ := all_motions J
  refine ⟨c,B,d,u,b,?_⟩
  intro x R h
  obtain ⟨a,A,g,o,w,r,m⟩ := z x R h
  refine ⟨a,A,g,o,w,r,?_⟩
  intro p F t K L M ht v n f k l q
  have s : Crosses A univ := by
    obtain ⟨i,hi⟩ := r.1
    obtain ⟨j,hj⟩ := r.2.1
    exact ⟨⟨i,mem_univ _,hi⟩,j,mem_univ _,hj⟩
  refine perturb p ht (by positivity) f k l ?_ s
  intro S
  have nn : 0 ≤ ∏ i ∈ S, t i := prod_nonneg fun i _ => ht i
  rw [Pi.sub_apply]
  by_cases hs : Crosses A S
  · obtain ⟨i,hi,T,t0,tl,tb⟩ := q S hs
    obtain ⟨j,hj,hj'⟩ := hs.2
    have e : ∃ j, j ∉ cut A S := ⟨⟨j,hj⟩,by simp [cut,hj']⟩
    rw [← t0]
    exact (m S i hi e M n _ (mul_nonneg v nn) T _ tl tb).trans_eq (by ring)
  rw [on_one_side p f hs,sub_self,norm_zero]
  positivity

end
end TargetGradedClusters

#print axioms TargetGradedClusters.Readings
#print axioms TargetGradedClusters.translate
