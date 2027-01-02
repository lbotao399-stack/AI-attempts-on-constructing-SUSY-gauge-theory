import TargetGenerationPolynomials.Root
import TargetReconstruction.Cone.Gns
import Mathlib.Analysis.Normed.Group.Quotient

/-! Realize the forward kernel before any momentum or generation assumption. The constant auxiliary action merely invokes the kernel realization theorem. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
def realizes (W : Word V → ℂ) (θ : Word V → Word V) (ρ : Word V → H) : Prop :=
  ∀ u v, future u → future v → ⟪ρ u,ρ v⟫_ℂ = W (θ u ++ v)

theorem existence (h : OS W θ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (v : Word V → E), realizes W θ v := by
  classical
  let J := {w : Word V // future w}
  let K : J → J → ℂ := fun u v => W (θ u.1 ++ v.1)
  have k : Cone.Gns.Laws K (fun _ => id) := by
    refine ⟨fun n c a => ?_,fun a b => ?_,fun a => rfl,
      fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun a => ⟨‖K a a‖,fun _ _ => le_rfl⟩⟩
    · exact (h.2.2 n (fun i => (a i).1) (fun i => (a i).2) c).1
    · exact TargetGenerationPolynomials.hermitian h a.2 b.2
  obtain ⟨E,n,i,c,v,_,r⟩ := Cone.Gns.realize k
  refine ⟨E,n,i,c,fun w => if t : future w then v ⟨w,t⟩ else 0,?_⟩
  intro u w hu hw
  simp only [dif_pos hu,dif_pos hw]
  exact r.gram _ _

end
end TargetThinQuotient

#print axioms TargetThinQuotient.realizes
#print axioms TargetThinQuotient.existence
