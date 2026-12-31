import ChargeLimit.BornAgree

/-! A reading can always be implemented by a finite linear combination
of boundary moments at the specified order. The choice of expansion
is fixed independent of all sectors and coefficients. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}
variable {D E : Data} {L K : Regulators}

def readings (n : ℕ) : Submodule ℂ (Data → ℂ) :=
  Submodule.span ℂ {F | ∃ u : Word, CompactWord u ∧ u.length = n ∧ F = fun D => D.moment u}

lemma same_reading {F : Data → ℂ} (h : F ∈ readings n) (he : Agrees D E n) :
    F D = F E := by
  induction h using Submodule.span_induction with
  | zero => rfl
  | add _ _ _ _ hx hy => rw [Pi.add_apply,Pi.add_apply,hx,hy]
  | smul z _ _ hx => rw [Pi.smul_apply,Pi.smul_apply,hx]
  | mem _ hu =>
    obtain ⟨u,_,hl,rfl⟩ := hu
    exact Agrees.moment u (hl.symm ▸ he)

theorem extraction (h : A ∈ homogeneous n) :
    ∃ F ∈ readings n, ∀ D M, AtOrder D M n → F D = M A := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0,(readings _).zero_mem,fun _ M _ => (map_zero M).symm⟩
  | mem _ hu =>
    obtain ⟨u,hc,hl,rfl⟩ := hu
    exact ⟨_,Submodule.subset_span ⟨u,hc,hl,rfl⟩,fun _ _ g => (g _ hc hl).symm⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨F,hF,hf⟩ := hx
    obtain ⟨G,hG,hg⟩ := hy
    exact ⟨_,(readings _).add_mem hF hG,fun D M h => by
      rw [Pi.add_apply,hf D M h,hg D M h,map_add]⟩
  | smul z _ _ hx =>
    obtain ⟨F,hF,hf⟩ := hx
    exact ⟨_,(readings _).smul_mem z hF,fun D M h => by
      rw [Pi.smul_apply,hf D M h,map_smul]⟩

def extract (h : A ∈ homogeneous n) := (extraction h).choose

lemma finite_reading (h : A ∈ homogeneous n) : extract h ∈ readings n :=
  (extraction h).choose_spec.1

lemma extract_eq (h : A ∈ homogeneous n) (hm : AtOrder D M n) :
    extract h D = M A := (extraction h).choose_spec.2 D M hm

end ChargeLimit.Born
