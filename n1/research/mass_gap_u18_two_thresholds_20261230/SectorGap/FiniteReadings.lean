import XuGap.DirectionalMatch

/-!
# A finite set of readings chosen before a scaling limit

No topology on the space of labels is needed. The functionals come
from the given separating family. Their number is bounded by the
number of displayed modes, even for an infinite-dimensional theory.
-/

noncomputable section
open Filter Topology XuGap

namespace SectorGap

variable {V I : Type} [AddCommGroup V] [Module ℂ V] (P : Separated I V)

def Reads (S : Submodule ℂ V) (K : Finset I) : Prop :=
  ∀ v ∈ S, (∀ i ∈ K, P.eval i v = 0) → v = 0

theorem finite_readings (S : Submodule ℂ V) [FiniteDimensional ℂ S] :
    ∃ K : Finset I, K.card ≤ Module.finrank ℂ S ∧ Reads P S K := by
  classical
  suffices ∀ n : ℕ, ∀ (W : Submodule ℂ V) [FiniteDimensional ℂ W],
      Module.finrank ℂ W ≤ n → ∃ K : Finset I, K.card ≤ Module.finrank ℂ W ∧ Reads P W K by
    exact this _ S le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W inst bound
    by_cases all : ∀ x ∈ W, x = 0
    · exact ⟨∅, Nat.zero_le _, fun x hx _ => all x hx⟩
    push_neg at all
    obtain ⟨x,hx,nz⟩ := all
    obtain ⟨i,hi⟩ : ∃ i, P.eval i x ≠ 0 := by
      by_contra! bad
      exact nz (P.detects fun j => (bad j).trans (map_zero _).symm)
    let U := W ⊓ LinearMap.ker (P.eval i)
    have drop : U < W := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro e
      have m : x ∈ U := e.symm ▸ hx
      exact hi (LinearMap.mem_ker.mp m.2)
    letI := Submodule.finiteDimensional_of_le drop.le
    have lt := Submodule.finrank_lt_finrank_of_lt drop
    obtain ⟨K,k,read⟩ := ih _ (lt.trans_le bound) U le_rfl
    refine ⟨insert i K, (Finset.card_insert_le i K).trans
      ((Nat.succ_le_succ k).trans lt), ?_⟩
    intro v hv z
    exact read v ⟨hv, LinearMap.mem_ker.mpr (z i (Finset.mem_insert_self _ _))⟩
      fun j hj => z j (Finset.mem_insert_of_mem hj)

structure Modes (V : Type) where
  n : ℕ
  c : Fin n → ℝ → ℂ
  v : Fin n → V

namespace Modes

variable (D : Modes V)

def sample (t : ℝ) := ∑ j, D.c j t • D.v j

def part (L : FinitePart) := ∑ j, L.value (D.c j) • D.v j

theorem value (L : FinitePart) (ℓ : V →ₗ[ℂ] ℂ) :
    L.value (fun t => ℓ (D.sample t)) = ℓ (D.part L) := by
  simp only [sample,part,map_sum,map_smul]
  exact L.scalar (L.expansion Finset.univ D.c (fun j => ℓ (D.v j)))

def acted (q : Module.End ℂ V) : Modes V :=
  ⟨D.n,D.c,fun j => q (D.v j)⟩

theorem acted_part (q : Module.End ℂ V) (L : FinitePart) :
    (D.acted q).part L = q (D.part L) := by simp only [part,acted,map_sum,map_smul]

theorem acted_sample (q : Module.End ℂ V) (t : ℝ) :
    (D.acted q).sample t = q (D.sample t) := by simp only [sample,acted,map_sum,map_smul]

variable (A B : Modes V)

def pool : Fin A.n ⊕ (Fin B.n ⊕ Fin D.n) → V :=
  Sum.elim A.v (Sum.elim B.v D.v)

def span : Submodule ℂ V := Submodule.span ℂ (Set.range (pool D A B))

theorem probes : ∃ K : Finset I, K.card ≤ A.n + B.n + D.n ∧ Reads P (span D A B) K := by
  letI : FiniteDimensional ℂ (span D A B) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨K,k,r⟩ := finite_readings P (span D A B)
  refine ⟨K,k.trans ?_,r⟩
  simpa only [Fintype.card_sum,Fintype.card_fin,add_assoc] using
    (finrank_range_le_card (R := ℂ) (pool D A B))

theorem in_span (L : FinitePart) : A.part L - B.part L - D.part L ∈ span D A B := by
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (show A.v j ∈ Set.range (pool D A B) from ⟨Sum.inl j,rfl⟩))
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (show B.v j ∈ Set.range (pool D A B) from ⟨Sum.inr (Sum.inl j),rfl⟩))
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (show D.v j ∈ Set.range (pool D A B) from ⟨Sum.inr (Sum.inr j),rfl⟩))

theorem part_eq {K : Finset I} (read : Reads P (span D A B) K)
    (limit : ∀ i ∈ K, Tendsto
      (fun t => P.eval i (A.sample t) - P.eval i (B.sample t) - P.eval i (D.sample t))
      atTop (𝓝 0)) (L : FinitePart) :
    A.part L - B.part L = D.part L := by
  apply sub_eq_zero.mp
  apply read _ (in_span D A B L)
  intro i hi
  have e := L.limit (limit i hi)
  change L.value ((fun t => P.eval i (A.sample t)) - (fun t => P.eval i (B.sample t)) -
    (fun t => P.eval i (D.sample t))) = 0 at e
  rw [map_sub,map_sub,A.value,B.value,D.value] at e
  rwa [map_sub,map_sub]

end Modes
end SectorGap

#print axioms SectorGap.finite_readings
#print axioms SectorGap.Modes.probes
#print axioms SectorGap.Modes.part_eq
