import ActualHeatFromSelectedWords432
import TargetReconstruction.Reconstruction.AxiomsWords

/-! Bind literal target Earlier / Reflected (relational word geometry)
to the selected shift / reflection operators, not independent choices. -/
namespace TargetReconstruction.Reconstruction.ActualSelected
open Paper Complex
open scoped SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem actualEarlierUnique (t : ℝ) {w u z : Word V}
    (h : Earlier t w u) (k : Earlier t w z) : u=z := by
  apply List.right_unique_forall₂' _ h k
  intro a b c hb hc
  refine Prod.ext (hb.1.trans hc.1.symm) (SchwartzMap.ext fun x=>?_)
  have he : x+t•EuclideanSpace.single 3 (1:ℝ)-t•EuclideanSpace.single 3 (1:ℝ)=x := by
    abel
  rw [←he, hb.2, hc.2]

theorem actualTargetFlipInvolution (x : Space) : flip (flip x)=x := by
  obtain ⟨y,rfl⟩ := TargetReconstruction.Donor.pointEquiv.surjective x
  rw [←TargetReconstruction.Donor.pointEquiv_flip,
    ←TargetReconstruction.Donor.pointEquiv_flip,LatticeDag.FieldNodes.flip_flip]

theorem actualReflectedUnique (o : Ops V) {w u z : Word V}
    (h : Reflected o w u) (k : Reflected o w z) : u=z := by
  have he : u.reverse=z.reverse := by
    apply List.right_unique_forall₂' _ h k
    intro a b c hb hc
    refine Prod.ext (hb.1.trans hc.1.symm) (SchwartzMap.ext fun x=>?_)
    calc
      b.2 x = b.2 (flip (flip x)) := by rw [actualTargetFlipInvolution]
      _ = conj (a.2 (flip x)) := hb.2 _
      _ = c.2 (flip (flip x)) := (hc.2 _).symm
      _ = c.2 x := by rw [actualTargetFlipInvolution]
  simpa using congrArg List.reverse he

/-- Actual selected Gram from the exact canonical reflection/shift
geometry and the derived true core contraction. No change in G. -/
theorem actualSelectedGramFromCanonical
    (o : Ops V) (G : Points V) (vec : Word V→H)
    (shift : ℝ≥0→Word V→Word V) (refl : Word V→Word V)
    (T : ℝ≥0→H→ₗ[ℂ] H)
    (hrefl : ∀ w,Reflected o w (refl w))
    (hshift : ∀ t w,Past w→Past (shift t w))
    (hEarlier : ∀ t w,Earlier (t:ℝ) w (shift t w))
    (hT : ∀ t w,Past w→T t (vec w)=vec (shift t w))
    (hContraction : ∀ t ψ,‖T t ψ‖≤‖ψ‖)
    (hGram : ∀ u w,Past u→Past w→⟪vec u,vec w⟫_ℂ=value G (refl u++w)) :
    ActualSelectedGram o G vec := by
  constructor
  · intro w u w' hw hu h
    rw [actualReflectedUnique o h (hrefl w)]
    exact hGram _ _ hw hu
  · intro t ht w u hw he
    let s : ℝ≥0 := ⟨t,ht⟩
    have hs : u=shift s w := actualEarlierUnique t he (hEarlier s w)
    rw [hs]
    exact ⟨hshift s w hw,by rw [←hT s w hw]; exact hContraction s _⟩

end
end TargetReconstruction.Reconstruction.ActualSelected
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualEarlierUnique
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualReflectedUnique
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSelectedGramFromCanonical
