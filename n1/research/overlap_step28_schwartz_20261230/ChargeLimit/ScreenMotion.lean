import ChargeLimit.ScreenGrade

/-! Converging finite formal sums with a fixed finite set of words. No topology or norm on the full word space is needed. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Physical GNS
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
variable {ι : Type} {l : Filter ι} {x y' : ι → Formal} {u v : Formal}
variable {A C : ι → GNS.End} {a c : GNS.End} {r : ι → ℂ}

structure Motion (l : Filter ι) (x : ι → Formal) (u : Formal) : Prop where
  shared : ∃ s : Finset Word, u.support ⊆ s ∧ ∀ i, (x i).support ⊆ s
  limit : ∀ b, Tendsto (fun i => x i b) l (𝓝 (u b))

lemma steady (u : Formal) : Motion l (fun _ => u) u :=
  ⟨⟨u.support,fun _ h => h,fun _ _ h => h⟩,fun _ => tendsto_const_nhds⟩

lemma Motion.add (hx : Motion l x u) (hy : Motion l y' v) :
    Motion l (fun i => x i + y' i) (u+v) := by
  classical
  obtain ⟨s,hs,hf⟩ := hx.shared
  obtain ⟨t,ht,hg⟩ := hy.shared
  refine ⟨⟨s ∪ t,Finsupp.support_add.trans (Finset.union_subset_union hs ht),fun i =>
    Finsupp.support_add.trans (Finset.union_subset_union (hf i) (hg i))⟩,fun b => ?_⟩
  simpa only [Finsupp.add_apply] using (hx.limit b).add (hy.limit b)

lemma Motion.sub (hx : Motion l x u) (hy : Motion l y' v) :
    Motion l (fun i => x i - y' i) (u-v) := by
  classical
  obtain ⟨s,hs,hf⟩ := hx.shared
  obtain ⟨t,ht,hg⟩ := hy.shared
  refine ⟨⟨s ∪ t,Finsupp.support_sub.trans (Finset.union_subset_union hs ht),fun i =>
    Finsupp.support_sub.trans (Finset.union_subset_union (hf i) (hg i))⟩,fun b => ?_⟩
  simpa only [Finsupp.sub_apply] using (hx.limit b).sub (hy.limit b)

lemma Motion.smul (hx : Motion l x u) (hr : Tendsto r l (𝓝 z)) :
    Motion l (fun i => r i • x i) (z • u) := by
  obtain ⟨s,hs,hf⟩ := hx.shared
  refine ⟨⟨s,Finsupp.support_smul.trans hs,fun i => Finsupp.support_smul.trans (hf i)⟩,fun b => ?_⟩
  simpa only [Finsupp.smul_apply,smul_eq_mul] using hr.mul (hx.limit b)

lemma motion_sum {α : Type} (s : Finset α) {F : ι → α → Formal} {G : α → Formal}
    (h : ∀ j, Motion l (fun i => F i j) (G j)) :
    Motion l (fun i => ∑ j ∈ s, F i j) (∑ j ∈ s, G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using steady (l:=l) 0
  | insert d s hd ih =>
    simp only [Finset.sum_insert hd]
    exact (h d).add ih

end ChargeLimit.Screen
