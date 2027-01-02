import ChargeVacuumBound
import AdjointWords

/-! # Invariance of the actual finite compact-word span -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper
open Filter
open scoped SchwartzMap Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory}

namespace IsChargeSequence

theorem test_compact {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h)
    (R : ℕ) : HasCompactSupport (h R) := by
  obtain ⟨A,B,hb⟩ := hh.support
  let M := max A (B * ((R:ℝ)+1))
  have hc := (isCompact_Icc (a:=fun _ : Fin 4 => -M) (b:=fun _ => M)).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
  refine hc.of_isClosed_subset (isClosed_tsupport _) (fun x hx => ?_)
  have ht := hb R x hx
  have hx' (i : Fin 4) : |x i| ≤ M := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ht.1.trans (le_max_left _ _)
    · exact (ht.2 j).trans (le_max_right _ _)
  exact ⟨x.ofLp,⟨fun i => (abs_le.mp (hx' i)).1,fun i => (abs_le.mp (hx' i)).2⟩,rfl⟩

end IsChargeSequence

namespace QuantumTheory
variable (Ω : T.domain)

theorem compact_word_vacuum : Ω ∈ T.compactWordDomain Ω :=
  Submodule.subset_span ⟨[],by simp,rfl⟩

theorem compact_word_product (w : List (Field × 𝓢(Space,ℂ)))
    (hc : ∀ p ∈ w, HasCompactSupport p.2) (x : T.domain)
    (hx : x ∈ T.compactWordDomain Ω) : T.word w x ∈ T.compactWordDomain Ω := by
  induction w with
  | nil => exact hx
  | cons p w ih =>
    exact compact_word_field Ω p.1 p.2 (hc p (by simp)) _
      (ih fun q hq => hc q (List.mem_cons_of_mem _ hq))

theorem compact_word_adjoint (w : List (Field × 𝓢(Space,ℂ)))
    (hc : ∀ p ∈ w, HasCompactSupport p.2) (x : T.domain)
    (hx : x ∈ T.compactWordDomain Ω) : T.chargeAdjWord w x ∈ T.compactWordDomain Ω := by
  induction w generalizing x with
  | nil => exact hx
  | cons p w ih =>
    obtain ⟨l,f⟩ := p
    apply ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) (T.chargeAdjField l f x)
    have hf : HasCompactSupport (chargeConjugateProfile f) := by
      refine (hc (l,f) (by simp)).of_isClosed_subset (isClosed_tsupport _) ?_
      apply closure_mono
      intro u hu hz
      exact hu (by rw [chargeConjugateProfile_apply,show f u = 0 from hz,star_zero])
    simp only [chargeAdjField,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (compact_word_field Ω m _ hf _ hx)

theorem compact_word_current (z y : ℂ) (α : Fin 2) (f : 𝓢(Space,ℂ))
    (hf : HasCompactSupport f) (x : T.domain) (hx : x ∈ T.compactWordDomain Ω) :
    T.currentReg z y f α x ∈ T.compactWordDomain Ω := by
  simp only [currentReg,supercurrent,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (compact_word_field Ω _ _ hf _ hx)

theorem compact_word_conjugate (z y : ℂ) (α : Fin 2) (f : 𝓢(Space,ℂ))
    (hf : HasCompactSupport f) (x : T.domain) (hx : x ∈ T.compactWordDomain Ω) :
    T.conjugateReg z y f α x ∈ T.compactWordDomain Ω := by
  simp only [conjugateReg,conjugateCurrent,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (compact_word_field Ω _ _ hf _ hx))

end QuantumTheory
end
end Paper
