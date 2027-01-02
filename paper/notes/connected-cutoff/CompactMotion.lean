import ChargeDensity

namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

namespace QuantumTheory

theorem compact_word_field (Ω : T.domain) (l : Field) (f : 𝓢(Space,ℂ))
    (hf : HasCompactSupport f) (x : T.domain) (hx : x ∈ T.compactWordDomain Ω) :
    T.field l f x ∈ T.compactWordDomain Ω := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨w,hw,rfl⟩ := h
    exact Submodule.subset_span ⟨(l,f)::w, List.forall_mem_cons.mpr ⟨hf,hw⟩,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end QuantumTheory

namespace IsWightman
variable (hw : IsWightman T)
include hw

theorem compact_word_motion {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum)
    (a : Space) (x : T.domain) (hx : x ∈ T.compactWordDomain Ω) :
    hw.translate a x ∈ T.compactWordDomain Ω := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem y h =>
    obtain ⟨w,hwc,rfl⟩ := h
    induction w with
    | nil =>
      have he : hw.translate a Ω = Ω := by
        apply Subtype.ext
        change T.poincare a 1 Ω = (Ω:T.H)
        rw [hΩ,hw.vacuum_invariant]
      change hw.translate a Ω ∈ _
      rw [he]
      exact Submodule.subset_span ⟨[],by simp,rfl⟩
    | cons p w ih =>
      rcases p with ⟨l,f⟩
      obtain ⟨hf,hw'⟩ := List.forall_mem_cons.mp hwc
      let g := SchwartzMap.compSubConstCLM ℂ a f
      have hg : HasCompactSupport g := hf.comp_homeomorph (Homeomorph.subRight a)
      have hh : hw.translate a (T.word ((l,f)::w) Ω) =
          ∑ m, covariance 1 l m • T.field m g (hw.translate a (T.word w Ω)) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact hw.covariant a 1 l f g (T.word w Ω) (hw.translate a (T.word w Ω))
          (fun x => by simp [g,lorentz_identity]) rfl
      rw [hh]
      exact Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (QuantumTheory.compact_word_field Ω m g hg _ (ih hw'))

end IsWightman
end
end Paper
