import SelectedSector.ProductDomain

/-! One maximal product suffices for both orders when the two
first charges are defined. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H] {ι L : Type} [Group L] [TopologicalSpace L]
    (Z : ContinuumSector S L ι)

theorem reverse_product (u v : WeylPair) {x z : H}
    (h : (((hermitian Z u).product (hermitian Z v)).closure S.resolution.dense).Rel x z) :
    ∃ y, (((hermitian Z v).product (hermitian Z u)).closure S.resolution.dense).Rel x y ∧
      ‖z‖ = ‖y‖ :=
  swap_domain (B:=(hermitian Z v).product (hermitian Z u)) ((keeps_real Z u).product (keeps_real Z v)) (fun w => order_norm Z u v w) h

theorem natural_domain (u v : WeylPair) (x : H) :
    (∃ z, bracketGraph (hermitian Z u) (hermitian Z v) x z) ↔
      (∃ y, ((hermitian Z u).closure S.resolution.dense).Rel x y) ∧
      (∃ y, ((hermitian Z v).closure S.resolution.dense).Rel x y) ∧
      ∃ z, (((hermitian Z u).product (hermitian Z v)).closure S.resolution.dense).Rel x z := by
  have h := keeps_real Z u
  have k := keeps_real Z v
  constructor
  · rintro ⟨_,p,q,hp,hq,_⟩
    exact ⟨((k.domain h x q).mp hq).2,((h.domain k x p).mp hp).2,p,
      ((h.domain k x p).mp hp).1⟩
  rintro ⟨hu,hv,p,hp⟩
  obtain ⟨q,hq,_⟩ := reverse_product Z u v hp
  exact ⟨_,p,q,(h.domain k x p).mpr ⟨hp,hv⟩,(k.domain h x q).mpr ⟨hq,hu⟩,rfl⟩

#print axioms XuGap.SelectedSector.reverse_product
#print axioms XuGap.SelectedSector.natural_domain
end XuGap.SelectedSector
