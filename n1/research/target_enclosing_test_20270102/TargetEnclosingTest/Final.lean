import TargetEnclosingTest.Common

/-! Uniform form of (8) for the original gap. The setup is geometric. The local field estimates and the identification of the limiting product remain hypotheses. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
def Diameter (x : J → E4) (R : ℝ) : Prop :=
  0 < R ∧ (∀ i j, dist (x i) (x j) ≤ R) ∧ ∃ i j, R ≤ dist (x i) (x j)

theorem diameter_of_distinct (x : J → E4) {i j : J} (h : x i ≠ x j) :
    ∃ R, Diameter x R := by
  let f := fun z : J × J => dist (x z.1) (x z.2)
  obtain ⟨u,_,v⟩ := Finset.exists_max_image Finset.univ f ⟨(i,j),Finset.mem_univ _⟩
  exact ⟨f u,lt_of_lt_of_le (dist_pos.mpr h) (v (i,j) (Finset.mem_univ _)),
    fun a b => v (a,b) (Finset.mem_univ _),u.1,u.2,le_rfl⟩

theorem all_motions (J : Type*) [Fintype J] :
    ∃ c B : ℝ, 0 < c ∧ c ≤ 1/16 ∧ 0 ≤ B ∧
      ∀ (x : J → E4) (R : ℝ), Diameter x R →
        ∃ (a : I4) (A : Finset J) (g : ℝ), 0 < g ∧ g = R / aspect J ∧ Split x g a A ∧
          ∀ S : Finset J, ∀ u ∈ cut A S, (∃ j, j ∉ cut A S) →
            ∀ (M : ℕ), 0 < M → ∀ (L : ℝ), 0 ≤ L →
            ∀ F : ℝ → ℂ, ∀ y : ℂ, Tendsto F atTop (𝓝 y) →
              (∀ s : ℝ, 0 ≤ s → Laws F s (cut A S)
                (centers (cut A S) (subcenters x S) a u s) a (g+s) c
                  (L/(g+s)^(5+M))) →
                ‖F 0 - y‖ ≤ B*L / M / g^M := by
  let D := max 1 (aspect J)
  have d : 1 ≤ D := le_max_left _ _
  obtain ⟨c,B,p,e,b,q⟩ := common J (zero_le_one.trans d)
  refine ⟨c,B,p,e,b,?_⟩
  intro x R r
  obtain ⟨h,a,A,l⟩ := split_axis x r.1 r.2.2
  have t : 0 < aspect J := by linarith
  have k : D * (R / aspect J) = R := by
    rw [show D = aspect J from max_eq_right (by linarith),mul_div_cancel₀ _ t.ne']
  refine ⟨a,A,R / aspect J, div_pos r.1 t,rfl,l,?_⟩
  intro S u m n M w L f F y v j
  have z (i j : ↥S) : dist (subcenters x S i) (subcenters x S j) ≤ D * (R / aspect J) := by
    rw [k]
    exact r.2.1 i.val j.val
  exact cluster w (div_pos r.1 t) d z (same_cut l ⟨u,m⟩ n) m (q S).2 b f j v

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Diameter
#print axioms TargetEnclosingTest.diameter_of_distinct
#print axioms TargetEnclosingTest.all_motions
