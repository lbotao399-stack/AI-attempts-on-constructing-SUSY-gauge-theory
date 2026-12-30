import LoScalarClaim

/-!
# A scalar smoothness criterion for the diagonal estimates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzRaw
namespace LorentzScalar

def Twice {T : Theory} {W : Type} (P : Words T W) (w : W) : Prop :=
  ContDiffAt ℝ 2 (fun s => (P.kernel (P.mirror w) (P.turn s w)).re) 0 ∧
    ContDiffAt ℝ 2 (fun s => (⟪P.val w,T.U.lor (boost s) (P.val w)⟫_ℂ).re) 0

def TwiceClaim : Prop :=
  ∀ {T : Theory} {W : Type} {K : ℝ → T.H →L[ℂ] T.H} {P : Words T W},
    Motions P → Functional P K → ∀ w, (∀ᶠ s : ℝ in 𝓝 0, Positive P (P.turn s w)) →
      Twice P w → Bounds P w

#print axioms LorentzScalar.Twice
#print axioms LorentzScalar.TwiceClaim
end LorentzScalar
