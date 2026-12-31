import SeaTranslations.Haar
import ActualOldNativeSignedStoredField432

/-! The literal old same-grid signed stored-link pushforward
preserves the original product Haar, by the existing exact
native arbitrary permutation and deterministic inversion
donors. No density or vacuum assumption. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.SeaTranslations
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldNativeSignedHaarIntegral432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(f:Config N.val→ℂ):
    (∫ U,f (actualOldOrdinarySignedNativeField432 N cut U h) ∂linkMeasure N.val)=
      ∫ U,f U ∂linkMeasure N.val:=by
  classical
  let p:=actualOldSignedNativeStoredEquiv432 cut h
  let j:Config N.val→Config N.val:=fun U e=>if ¬h.2 e.2 then (U e)⁻¹ else U e
  have he:(fun U:Config N.val=>actualOldOrdinarySignedNativeField432 N cut U h)=
      fun U=>j (fun e=>U (p e)):=by
    funext U e
    rw [actualOldNativeSignedStoredValue432]
    by_cases hs:h.2 e.2 <;> simp [hs,j,p,actualOldSignedNativeStoredEquiv432]
  rw [he]
  exact (relabel_integral p (fun U=>f (j U))).trans
    (flip_integral (fun e:Link N.val=>¬h.2 e.2) f)

end Step17Source.Occupied.Marked
