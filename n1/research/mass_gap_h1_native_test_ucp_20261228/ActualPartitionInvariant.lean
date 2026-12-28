import XuGap.ActualTemperedTestPartition
import XuGap.TransferKernel
noncomputable section
open Set
open scoped SchwartzMap ContDiff ENat
namespace XuGap

theorem actualTemperedTest_partition_invariant {ι : Type*} (s : Finset ι)
    (A : ι → Set Momentum) (b : ι → Momentum → ℂ)
    (hb : ∀ i, (b i).HasTemperateGrowth)
    (hbs : ∀ i, Function.support (b i) ⊆ A i)
    (V : Submodule ℂ 𝓢(Momentum,ℂ))
    (hV : ∀ i (g : 𝓢(Momentum,ℂ)), g∈V → SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (hb i) g ∈ V)
    (f : 𝓢(Momentum,ℂ)) (hfV : f∈V)
    (hcover : ∀ x, f x ≠ 0 → ∃ i ∈ s, b i x = 1) :
    f ∈ Submodule.span ℂ (⋃ i ∈ s, (actualTestsIn (A i) ⊓ V : Set 𝓢(Momentum,ℂ))) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have h0 : f=0 := by
      ext x
      by_contra h
      obtain ⟨i,hi,_⟩ := hcover x h
      exact Finset.not_mem_empty i hi
    rw [h0]
    exact Submodule.zero_mem _
  | @insert i s hi ih =>
    let g := SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (hb i) f
    let k := f-g
    have hg : g ∈ actualTestsIn (A i) := by
      intro x hx
      apply hbs i
      change b i x ≠ 0
      intro hz
      apply hx
      change f x*b i x=0
      rw [hz,mul_zero]
    have hcover' : ∀ x, k x ≠ 0 → ∃ j ∈ s, b j x=1 := by
      intro x hk
      have hfx : f x≠0 := by
        intro h0
        apply hk
        change f x-f x*b i x=0
        rw [h0,zero_mul,sub_zero]
      obtain ⟨j,hj,hbj⟩ := hcover x hfx
      rcases Finset.mem_insert.mp hj with hji|hjs
      · exfalso
        apply hk
        change f x-f x*b i x=0
        rw [hji] at hbj
        rw [hbj,mul_one,sub_self]
      · exact ⟨j,hjs,hbj⟩
    have hgV : g∈V := hV i f hfV
    have hkV : k∈V := V.sub_mem hfV hgV
    have hk := ih k hkV hcover'
    have hg' : g ∈ Submodule.span ℂ (⋃ j ∈ insert i s, (actualTestsIn (A j) ⊓ V : Set 𝓢(Momentum,ℂ))) :=
      Submodule.subset_span (Set.mem_iUnion.2 ⟨i,Set.mem_iUnion.2 ⟨Finset.mem_insert_self i s,⟨hg,hgV⟩⟩⟩)
    have hmono : (⋃ j ∈ s, (actualTestsIn (A j) ⊓ V : Set 𝓢(Momentum,ℂ))) ⊆
        ⋃ j ∈ insert i s, (actualTestsIn (A j) ⊓ V : Set 𝓢(Momentum,ℂ)) := by
      intro z hz
      simp only [Set.mem_iUnion] at hz ⊢
      obtain ⟨j,hj,hz⟩ := hz
      exact ⟨j,Finset.mem_insert_of_mem hj,hz⟩
    have hfk : f=g+k := by dsimp [k]; abel
    rw [hfk]
    exact Submodule.add_mem _ hg' (Submodule.span_mono hmono hk)

#print axioms XuGap.actualTemperedTest_partition_invariant
end XuGap
