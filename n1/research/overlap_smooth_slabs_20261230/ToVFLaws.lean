import ToVFClaim
import ToVJTensor

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {m : ℕ}
  {A : Chart T M P} (F : Frame A m) {ψ : ℕ → SpaceTest →ₗ[ℂ] Test}

theorem normalized (h : Profiles ψ) : SimpleProbes A (encode F ψ) := by
  obtain ⟨_,_,η,p,_,a⟩ := h
  intro q
  refine ⟨F.scale q,F.nz q,fun g hg => ⟨η,p,?_⟩⟩
  filter_upwards [a g hg] with n e
  refine ⟨ψ n g,e,fun k => ?_,(F.pure q).2⟩
  change [A.letter (F.part (A.label q) k) (ψ n g)] = _
  rw [(F.pure q).1]

theorem shrinks (h : Profiles ψ) : Shrinking R (encode F ψ) := by
  intro V g _ s hs
  filter_upwards [h.2.1 s hs] with n hn
  intro k
  refine ⟨F.singleton _ _ (h.1 n g),?_⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  rw [A.support]
  exact ⟨h.1 _ _,hn g⟩

theorem probe_flip (h : Profiles ψ) : ProbeFlip R (encode F ψ) := by
  intro V g f hg e
  have hf : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact hg ?_
    intro y hy
    exact subset_tsupport _ (show g y ≠ 0 from fun a => hy (by rw [e,a,map_zero]))
  obtain ⟨η,_,even,b⟩ := h.2.2
  filter_upwards [b g hg,b f hf] with n ng nf
  obtain ⟨π,p⟩ := F.mirror V
  refine ⟨π,fun k => ⟨?_,?_⟩⟩
  · have a (t y) : ψ n f (planeEmbed y+clock (-t)) = conj (ψ n g (planeEmbed y+clock t)) := by
      rw [← slice_apply,← slice_apply,nf.2,ng.2,SchwartzMap.smul_apply,SchwartzMap.smul_apply,
        smul_eq_mul,smul_eq_mul,even,e,map_mul,Complex.conj_ofReal]
    change [A.letter (F.part (T.star V) (π k)) (ψ n f)] = _
    rw [(p k).2 _ _ a]
    rfl
  change F.weight (T.star V) (π k) = conj (F.weight V k) * internal R [A.letter (F.part V k) (ψ n g)]
  rw [internal,internal,mul_one,F.rows _ _ 0]
  exact (p k).1

theorem probe_shift (h : Profiles ψ) : ProbeShift M (encode F ψ) := by
  intro x V g f hg e
  have hf : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (IsCompact.image (show IsCompact (tsupport g) from hg)
        (show Continuous (fun y => y + x) by fun_prop)) ?_
    intro y hy
    refine ⟨y-x,subset_tsupport _ ?_,sub_add_cancel _ _⟩
    exact fun a => hy (by rw [← sub_add_cancel y x,e,a])
  obtain ⟨η,_,_,b⟩ := h.2.2
  filter_upwards [b g hg,b f hf] with n ng nf
  refine ⟨Equiv.refl _,fun k => ⟨?_,rfl⟩⟩
  have a (z) : ψ n f (z + planeEmbed x) = ψ n g z := by
    obtain ⟨t,y,rfl⟩ : ∃ t y,planeEmbed y + clock t = z := ⟨_,_,decompose z⟩
    have u : (planeEmbed y+clock t)+planeEmbed x = planeEmbed (y+x)+clock t := by
      rw [map_add]
      abel
    rw [u,← slice_apply,← slice_apply,nf.2,ng.2,SchwartzMap.smul_apply,SchwartzMap.smul_apply,e]
  change [A.letter (F.part V k) (ψ n f)] = _
  rw [F.spatial _ _ _ _ a]
  rfl

#print axioms GapWords.normalized
#print axioms GapWords.shrinks
#print axioms GapWords.probe_flip
#print axioms GapWords.probe_shift
end GapWords
