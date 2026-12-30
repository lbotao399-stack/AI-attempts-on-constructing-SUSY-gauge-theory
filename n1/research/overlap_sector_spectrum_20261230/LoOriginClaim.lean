import LoRawClaim

/-!
# The boost germ on all positive, compactly supported words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open GoT GoT.Theory
namespace LorentzRaw

def OriginClaim : Prop :=
  ∀ {T : Theory} {W : Type} {K : ℝ → T.H →L[ℂ] T.H} {P : Words T W},
    Motions P → Functional P K → Total P →
    ∀ w, IsCompact (P.foot w) → Positive P w → Small P w

#print axioms LorentzRaw.OriginClaim
end LorentzRaw
