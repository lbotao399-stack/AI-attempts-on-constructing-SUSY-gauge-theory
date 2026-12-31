import ChargeLimit.HeatBoxes

/-! The separated product readings determine an entire locally
continuous linear table. Tensor density is applied after cutting to
a compact rectangle. Every use of linearity has a common panel. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat

open Ordered Tubes
variable {k n : ℕ} {D D' : Data} {l : Fin k → Paper.Field}

def BoxReads (D D' : Data) (l : Fin k → Paper.Field) : Prop :=
  ∀ f : Fin k → Test, Mask f → D.get l (packetTest f) = D'.get l (packetTest f)

lemma BoxReads.cut (h : BoxReads D D' l) (hd : LocalLinear D) (hd' : LocalLinear D')
    {g : Fin k → Test} (hg : Mask g) (φ : 𝓢(Points k,ℂ)) :
    D.get l (multiply (packetTest g) φ) = D'.get l (multiply (packetTest g) φ) := by
  obtain ⟨n,hn⟩ := order_iff_local.mp hg.ordered
  let L : 𝓢(Points k,ℂ) →L[ℂ] localTests k n :=
    (multiply (packetTest g)).codRestrict (localTests k n) (fun ψ =>
      local_support.mpr (((multiply_support _ ψ).trans inter_subset_left).trans (local_support.mp hn)))
  obtain ⟨F,hF⟩ := hd l n
  obtain ⟨G,hG⟩ := hd' l n
  have he : F.comp L = G.comp L := by
    refine ContinuousLinearMap.ext_on (SchwartzKernel.products_dense X k) ?_
    rintro P ⟨f,_,hP⟩
    change F (L P) = G (L P)
    have hm : (L P).val = packetTest (fun i => multiply (g i) (f i)) := by
      ext x
      change multiply (packetTest g) P x = ∏ i, multiply (g i) (f i) (x i)
      simp only [multiply_apply,Finset.prod_mul_distrib,hP]
      rfl
    rw [← hF,← hG,hm]
    exact h _ (hg.mul f)
  exact (hF (L φ)).trans ((DFunLike.congr_fun he φ).trans (hG (L φ)).symm)

lemma exhaust {ι : Type*} (s : Finset ι) (U : ι → Set (Points k))
    (g : ι → 𝓢(Points k,ℂ)) (hu : ∀ i, ∀ x ∈ U i, g i x = 1)
    (F : LocalMap k n)
    (hg : ∀ i, ∀ φ : localTests k n, ∀ h : multiply (g i) φ.val ∈ localTests k n,
      F ⟨_,h⟩ = 0)
    (φ : localTests k n) (hc : ∀ x, φ.val x ≠ 0 → ∃ i ∈ s, x ∈ U i) : F φ = 0 := by
  classical
  induction s using Finset.induction_on generalizing φ with
  | empty =>
    have he : φ = 0 := by
      apply Subtype.ext
      ext x
      exact Classical.byContradiction fun hx => by simpa using hc x hx
    rw [he,map_zero]
  | @insert i s _ ih =>
    have hm : multiply (g i) φ.val ∈ localTests k n := local_support.mpr
      (((multiply_support _ _).trans inter_subset_right).trans (local_support.mp φ.property))
    let ψ : localTests k n := ⟨_,hm⟩
    have he : F ψ = 0 := hg i φ hm
    have hn : F (φ-ψ) = 0 := by
      apply ih
      intro x hx
      change φ.val x - multiply (g i) φ.val x ≠ 0 at hx
      rw [multiply_apply] at hx
      have hφ : φ.val x ≠ 0 := fun h => hx (by rw [h,mul_zero,sub_zero])
      obtain ⟨j,hj,hx'⟩ := hc _ hφ
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hx (by rw [hu _ _ hx',one_mul,sub_self])).elim
      exact ⟨j,hj,hx'⟩
    rwa [map_sub,he,sub_zero] at hn

theorem BoxReads.all (h : BoxReads D D' l) (hd : LocalLinear D) (hd' : LocalLinear D')
    (φ : 𝓢(Points k,ℂ)) (ho : TimeOrdered φ) : D.get l φ = D'.get l φ := by
  obtain ⟨n,hn⟩ := order_iff_local.mp ho
  obtain ⟨F,hF⟩ := hd l n
  obtain ⟨G,hG⟩ := hd' l n
  let J := ↥(tsupport φ)
  choose g U hg hu hx h1 using fun x : J => mask_exists (ho.2 x.property)
  obtain ⟨s,hs⟩ := ho.1.isCompact.elim_finite_subcover U hu
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  rw [hF ⟨φ,hn⟩,hG ⟨φ,hn⟩]
  apply sub_eq_zero.mp
  refine exhaust s U (fun j => packetTest (g j)) h1 (F-G) ?_ ⟨φ,hn⟩ ?_
  · intro i ψ hψ
    rw [sub_apply,← hF,← hG]
    exact sub_eq_zero.mpr (h.cut hd hd' (hg i) ψ.val)
  intro x hw
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs (subset_tsupport _ hw))
  exact ⟨i,hi,hx'⟩

end ChargeLimit.Heat
