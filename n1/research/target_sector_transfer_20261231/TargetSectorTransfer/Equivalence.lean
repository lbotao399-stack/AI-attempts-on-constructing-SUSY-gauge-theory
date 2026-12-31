import TargetSectorTransfer.Core
import TargetSectorTransfer.Read
import TargetSectorTransfer.Unique
import TargetSectorTransfer.Result

/-! Reconstruct and identify the smooth supercharges of an arbitrary mixture. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- Extend the word operators with the original adjoint variation.
We use the energy extension and limit theorems of TargetReconstruction.ChargeExtension. -/
theorem sufficient (W : Wightman o T) (R : Regular T) (C : Criteria o T δ δstar) :
    ∃ Q Qstar, ChargeLaws o T δ δstar Q Qstar := by
  obtain ⟨A,B,D,z⟩ := with_zero W C
  obtain ⟨a,b,K⟩ := on_core W C D z
  obtain ⟨E,e,f,d⟩ := Extension.Compose.scale W R
  have bound := Extension.boundNode V o T δ δstar A B a b E W R D K e
  have extend := Extension.extendNode V o T E W R e
  choose q hq r using fun α => extend (a α) (fun k x => (bound α k x).1)
  choose q' hq' r' using fun α => extend (b α) (fun k x => (bound α k x).2)
  exact ⟨q,q',Extension.Compose.laws W R e D K f d hq hq'
    (fun α k => ⟨k+1,2,r α k⟩) (fun α k => ⟨k+1,2,r' α k⟩)⟩

/-- A test on fields and vacuum matrix elements, without a unique vacuum hypothesis. -/
theorem criterion (W : Wightman o T) (R : Regular T) :
    (∃ Q Qstar, ChargeLaws o T δ δstar Q Qstar) ↔ Criteria o T δ δstar := by
  exact ⟨fun ⟨_,_,D⟩ => necessary W D, sufficient W R⟩

/-- The same two variations work in the mixture exactly when they work almost everywhere.
The reverse direction does not integrate any choice of sector charges. -/
theorem equivalence (W : Wightman o T) (R : Regular T)
    (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤)
    {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V}
    (dec : Decomposes o T W P F) :
    (∃ Q Qstar, ChargeLaws o T δ δstar Q Qstar) ↔
      ∀ᵐ s ∂P, ∃ A B, ChargeLaws o (F s) δ δstar A B := by
  constructor
  · rintro ⟨Q,Qstar,D⟩
    exact sectorCharges V o T W R hb S P F dec δ δstar Q Qstar D
  intro h
  refine sufficient W R (read dec ?_)
  filter_upwards [h] with s hs
  exact (criterion (dec.wightman s) (dec.regular s)).mp hs

#print axioms TargetReconstruction.SectorTransfer.equivalence
#print axioms TargetReconstruction.SectorTransfer.unique

end
end TargetReconstruction.SectorTransfer
