import ExactContacts.TwoRows
import ExactContacts.NormalLift

/-! # The complete gluino bilinear subspace has the literal alternating lift -/

noncomputable section
open LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.NameList
open SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

theorem six_word {l : List Factor} (h : wordWeight l = 6) :
    (∃ ds μ ν i, l = [((.curv ds μ ν),i)]) ∨
    (∃ α β i j, l = [basisRow α i,basisRow β j]) := by
  rcases l with _|⟨p,_|⟨q,_|⟨r,l⟩⟩⟩
  · contradiction
  · change p.1.weight + 0 = 6 at h
    rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),i⟩
    · exact Or.inl ⟨ds,μ,ν,i,rfl⟩
    simp only [Letter.weight] at h
    omega
  · change p.1.weight + (q.1.weight + 0) = 6 at h
    rcases p with ⟨(_|⟨d,α⟩),i⟩ <;> rcases q with ⟨(_|⟨f,β⟩),j⟩ <;>
      simp only [Letter.weight] at h <;> try omega
    have u : d = [] := List.length_eq_zero_iff.mp (by omega)
    have v : f = [] := List.length_eq_zero_iff.mp (by omega)
    subst d f
    exact Or.inr ⟨α,β,i,j,rfl⟩
  change p.1.weight + (q.1.weight + (r.1.weight + wordWeight l)) = 6 at h
  have := p.1.three_le
  have := q.1.three_le
  have := r.1.three_le
  omega

theorem twoRows_six {p q : Factor} (e : p ≠ q) {P : Raw} (h : P ∈ SectorGap.LocalOrder.Jets.level 6) :
    (twoRows p q).value P = pairing (alternatingPair p q) P • blade := by
  unfold SectorGap.LocalOrder.Jets.level at h
  induction h using Submodule.span_induction with
  | mem Q w =>
    obtain ⟨l,b,rfl⟩ := w
    rcases six_word b with ⟨ds,μ,ν,i,rfl⟩|⟨α,β,i,j,rfl⟩
    · rw [alternate_reading,word_one,twoRows_curv]
      simp
    exact twoRows_pair e α β i j
  | zero => rw [map_zero,map_zero,zero_smul]
  | add U V _ _ a b => rw [map_add,map_add,a,b,add_smul]
  | smul c U _ a => rw [map_smul,map_smul,a,smul_eq_mul,mul_smul]

theorem normal_alternating (α β : Fin 4) (i j : Fin 3) :
    Normal 6 (alternatingPair (basisRow α i) (basisRow β j)) := by
  have d (α β : Fin 4) (i j : Fin 3) : word [basisRow α i,basisRow β j] ∈ Jets.slice 6 :=
    Submodule.subset_span ⟨_,rfl,grouped_small (by change 6 ≤ 11; decide : wordWeight
      [basisRow α i,basisRow β j] ≤ 11),rfl⟩
  refine ⟨sub_mem (d α β i j) (d β α j i),fun Z h => ?_⟩
  by_cases e : basisRow α i = basisRow β j
  · rw [e,alternatingPair,sub_self,map_zero]; rfl
  have t : (twoRows (basisRow α i) (basisRow β j)).value Z = 0 :=
    (Submodule.mem_iInf (fun Φ : Smooth => LinearMap.ker Φ.value.toLinearMap)).mp h.2
      (twoRows (basisRow α i) (basisRow β j))
  rw [twoRows_six e (slice_le _ h.1)] at t
  exact (smul_eq_zero.mp t).resolve_right two_forms

theorem normal_singlet (α β : Fin 4) :
    Normal 6 (singletRaw α β - singletRaw β α) := by
  rw [singletRaw,singletRaw,← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_three]
  exact ((normal_alternating α β 0 0).add (normal_alternating α β 1 1)).add
    (normal_alternating α β 2 2)

theorem normal_plus : Normal 6 plusRaw := by
  rw [plus_difference]
  exact (normal_singlet 1 0).smul _

theorem section_plus : sectionMap plusLabel = plusRaw :=
  (section_at (V := plusLabel) (P := plusRaw) rfl).trans normal_plus.fixed

end ExactContacts
