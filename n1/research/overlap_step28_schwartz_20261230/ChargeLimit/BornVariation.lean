import ChargeLimit.BornCharges
import ChargeLimit.Transfer
import ChargeLimit.Rigidity

/-! A compact bilinear variation with nonzero matrix element, on
any Wightman domain, by passage to the canonical field word core. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical LatticeWard
variable {R : QuantumTheory} {q : 𝓢(Points 2,ℂ)} {z y t : ℂ}
variable {A B : Supersymmetry R}
open CoreDomain

theorem variation_witness (W : IsWightman R) (hi : Physical.Connected (kin W))
    (A : Supersymmetry R) :
    ∃ (α : Fin 2) (f : Test), HasCompactSupport (⇑f) ∧
      ∃ u v, variation R 1 α true f u v ≠ 0 := by
  have hs := FromTarget.local_laws (word_domain (kin W) (base W)) (restrictSUSY (kin W) A)
  have hw := wightman (kin W) W
  have hc : Physical.Connected (kin hw) := by
    obtain ⟨f,g,hg⟩ := hi
    exact ⟨f,g,hg⟩
  obtain ⟨α,f,hf,u,v,he⟩ := nontrivial_variation hw hc hs.bilinear hs.mixed
  exact ⟨α,f,hf,incl (kin W) u,incl (kin W) v,he⟩

lemma transformation_eq (A : Supersymmetry R) (α : Fin 2) (f : Test) (u v : R.domain) :
    ⟪(u:R.H), A.Q α (R.field (.bilinear true) f v)⟫_ℂ -
      ⟪(R.field (.bilinear false) (mirror f) u:R.H), A.Q α v⟫_ℂ =
      A.w * variation R 1 α true f u v := by
  rw [← Physical.variation_scale]
  exact A.transformation α true f (mirror f) u v (mirror_apply f)

end ChargeLimit.Born
