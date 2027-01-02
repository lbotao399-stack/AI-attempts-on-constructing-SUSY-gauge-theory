import ChargeTranslate
import ChargeVacuum

/-! # Physical odd words at spacelike separated translates

The adjoint identities of Paper.Target give a packing estimate directly
in the vacuum Hilbert norm. No spectral projectors or gap are used.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper
open scoped InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)
local notation "Word" => List (Field × 𝓢(Space,ℂ))

def QuantumTheory.chargeAdjField (T : QuantumTheory) (l : Field) (f : Test) :
    T.domain →ₗ[ℂ] T.domain := ∑ m, conjugation l m •
      T.field m (f.postcompCLM Complex.conjCLE.toContinuousLinearMap)

def QuantumTheory.chargeAdjWord (T : QuantumTheory) : Word → T.domain →ₗ[ℂ] T.domain
  | [] => LinearMap.id
  | (l,f)::w => (T.chargeAdjWord w).comp (T.chargeAdjField l f)

namespace IsWightman

theorem charge_adj_field (hw : IsWightman T) (l : Field) (f : Test)
    (ψ χ : T.domain) :
    ⟪(T.field l f ψ:T.H),(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),(T.chargeAdjField l f χ:T.H)⟫_ℂ := by
  rw [hw.adjoint l f (f.postcompCLM Complex.conjCLE.toContinuousLinearMap) ψ χ
    (fun _ => rfl)]
  simp only [QuantumTheory.chargeAdjField,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,inner_sum,inner_smul_right]

end IsWightman

namespace IsWightman

theorem charge_adj_word (hw : IsWightman T) (w : Word) (ψ χ : T.domain) :
    ⟪(T.word w ψ:T.H),(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),(T.chargeAdjWord w χ:T.H)⟫_ℂ := by
  induction w generalizing χ with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨l,f⟩ := p
    change ⟪(T.field l f (T.word w ψ):T.H),(χ:T.H)⟫_ℂ = _
    rw [hw.charge_adj_field,ih]
    rfl

end IsWightman

namespace IsWightman

theorem charge_adj_shift (hw : IsWightman T) (a : Space) (w : Word)
    (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) :
    T.poincare a 1 (T.chargeAdjWord w Ω) = T.chargeAdjWord (chargeShiftWord a w) Ω := by
  apply (T.poincare a 1).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply hw.dense_domain.eq_of_inner_right ℂ
  intro v hv
  let ψ : T.domain := ⟨v,hv⟩
  let χ : T.domain := ⟨T.poincare a 1 v,hw.poincare_domain a 1 v hv⟩
  rw [← (T.poincare a 1).inner_map_map v ((T.poincare a 1).symm _),
    LinearIsometryEquiv.apply_symm_apply]
  change ⟪(ψ:T.H),(T.chargeAdjWord w Ω:T.H)⟫_ℂ =
    ⟪(χ:T.H),(T.chargeAdjWord (chargeShiftWord a w) Ω:T.H)⟫_ℂ
  rw [← hw.charge_adj_word,← hw.charge_adj_word,
    ← (T.poincare a 1).inner_map_map (T.word w ψ:T.H) (Ω:T.H),
    hw.word_shift a w ψ χ rfl,hΩ,hw.vacuum_invariant]

end IsWightman

private theorem charge_word_smul (w : Word) (z : ℂ) (ψ : T.domain) :
    T.word w (z • ψ) = z • T.word w ψ := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change T.field p.1 p.2 (T.word w (z • ψ)) = _
    rw [ih,map_smul]
    rfl

private theorem charge_word_sum (w : Word) (v : Field → T.domain) :
    T.word w (∑ i, v i) = ∑ i, T.word w (v i) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change T.field p.1 p.2 (T.word w (∑ i, v i)) = _
    rw [ih,map_sum]
    rfl

private theorem charge_field_swap (hw : IsWightman T)
    (l : Field) (f : Test) (w : Word)
    (hs : ∀ p ∈ w, ∀ x ∈ tsupport f, ∀ y ∈ tsupport p.2, lorentzForm (x-y) (x-y) < 0)
    (ψ : T.domain) :
    T.field l f (T.word w ψ) = (open Classical in
      if l.fermionic then chargeWordSign w else (1:ℂ)) • T.word w (T.field l f ψ) := by
  classical
  induction w with
  | nil => simp [QuantumTheory.word,chargeWordSign]
  | cons p w ih =>
    obtain ⟨m,g⟩ := p
    specialize ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    change T.field l f (T.field m g (T.word w ψ)) =
      _ • T.field m g (T.word w (T.field l f ψ))
    rw [hw.local_ _ _ _ _ (hs (m,g) (by simp)),ih,map_smul,← mul_smul,chargeWordSign]
    by_cases hl : l.fermionic <;> by_cases hm : m.fermionic <;>
      simp [chargeFieldSign,hl,hm]

private theorem charge_adj_field_swap (hw : IsWightman T)
    (l : Field) (f : Test) (w : Word) (ho : chargeWordSign w = -1)
    (hs : ∀ p ∈ w, ∀ x ∈ tsupport f, ∀ y ∈ tsupport p.2, lorentzForm (x-y) (x-y) < 0)
    (ψ : T.domain) :
    T.chargeAdjField l f (T.word w ψ) =
      chargeFieldSign l • T.word w (T.chargeAdjField l f ψ) := by
  let g := f.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hg : tsupport g ⊆ tsupport f := by
    apply closure_mono
    intro x hx hz
    change star (f x) ≠ 0 at hx
    exact hx (by rw [show f x = 0 from hz,star_zero])
  simp only [QuantumTheory.chargeAdjField,LinearMap.sum_apply,LinearMap.smul_apply,
    charge_word_sum,charge_word_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases he : conjugation l m = 0
  · simp [he]
  have hs' := charge_field_swap hw m g w (fun p hp x hx => hs p hp x (hg hx)) ψ
  rw [ho] at hs'
  have hsign : chargeFieldSign l = chargeFieldSign m := by
    cases l <;> cases m <;> first | rfl | simp [conjugation] at he
  change conjugation l m • T.field m g (T.word w ψ) =
    chargeFieldSign l • conjugation l m • T.word w (T.field m g ψ)
  rw [hs',hsign]
  exact smul_comm _ _ _

namespace IsWightman

theorem charge_adj_word_swap (hw : IsWightman T)
    (u w : Word) (ho : chargeWordSign w = -1)
    (hs : ∀ p ∈ u, ∀ q ∈ w, ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2,
      lorentzForm (x-y) (x-y) < 0) (ψ : T.domain) :
    T.chargeAdjWord u (T.word w ψ) = chargeWordSign u • T.word w (T.chargeAdjWord u ψ) := by
  induction u generalizing ψ with
  | nil => simp [QuantumTheory.chargeAdjWord,chargeWordSign]
  | cons p u ih =>
    obtain ⟨l,f⟩ := p
    rw [QuantumTheory.chargeAdjWord,LinearMap.comp_apply,LinearMap.comp_apply,
      charge_adj_field_swap hw l f w ho (hs (l,f) (by simp)),map_smul,
      ih (fun p hp => hs p (List.mem_cons_of_mem _ hp)),chargeWordSign,mul_smul]

end IsWightman

namespace IsWightman

theorem charge_odd_pair (hw : IsWightman T)
    (u w : Word) (hu : chargeWordSign u = -1) (ho : chargeWordSign w = -1)
    (hs : ∀ p ∈ u, ∀ q ∈ w, ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2,
      lorentzForm (x-y) (x-y) < 0) (Ω : T.domain) :
    ⟪(T.word u Ω:T.H),(T.word w Ω:T.H)⟫_ℂ =
      -⟪(T.chargeAdjWord w Ω:T.H),(T.chargeAdjWord u Ω:T.H)⟫_ℂ := by
  rw [hw.charge_adj_word,hw.charge_adj_word_swap u w ho hs,hu,neg_one_smul,
    Submodule.coe_neg,inner_neg_right,← inner_conj_symm (Ω:T.H) (T.word w _ : T.H),
    hw.charge_adj_word,inner_conj_symm]

end IsWightman

private theorem charge_sum_square {ι : Type*} [Fintype ι]
    (u v : ι → T.H) (h : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = -⟪v j,v i⟫_ℂ) :
    ‖∑ i, u i‖^2 + ‖∑ i, v i‖^2 = ∑ i, (‖u i‖^2 + ‖v i‖^2) := by
  apply Complex.ofReal_injective
  have hh (x : T.H) : ((‖x‖^2 : ℝ) : ℂ) = ⟪x,x⟫_ℂ := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
    rfl
  simp only [Complex.ofReal_add,Complex.ofReal_sum,hh,sum_inner,inner_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hj
  rw [h i j hj.symm,neg_add_cancel]

namespace IsWightman

theorem charge_odd_packing (hw : IsWightman T)
    {ι : Type*} [Fintype ι] (w : Word) (ho : chargeWordSign w = -1)
    (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) (a : ι → Space)
    (hs : ∀ i j, i ≠ j → ∀ p ∈ chargeShiftWord (a i) w, ∀ q ∈ chargeShiftWord (a j) w,
      ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, lorentzForm (x-y) (x-y) < 0) :
    ‖∑ i, T.poincare (a i) 1 (T.word w Ω)‖^2 ≤
      (Fintype.card ι : ℝ) * (‖(T.word w Ω:T.H)‖^2 + ‖(T.chargeAdjWord w Ω:T.H)‖^2) := by
  have he (i : ι) : T.poincare (a i) 1 Ω = Ω := by rw [hΩ,hw.vacuum_invariant]
  have hs' := charge_sum_square (T:=T)
    (fun i => T.poincare (a i) 1 (T.word w Ω))
    (fun i => T.poincare (a i) 1 (T.chargeAdjWord w Ω))
    (fun i j hij => by
      rw [hw.word_shift (a i) w Ω Ω (he i),hw.word_shift (a j) w Ω Ω (he j),
        hw.charge_adj_shift _ w Ω hΩ,hw.charge_adj_shift _ w Ω hΩ]
      exact hw.charge_odd_pair _ _ ((chargeShift_sign _ w).trans ho)
        ((chargeShift_sign _ w).trans ho) (hs i j hij) Ω)
  simp only [LinearIsometryEquiv.norm_map,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs'
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hs'

end IsWightman

end
end Paper
