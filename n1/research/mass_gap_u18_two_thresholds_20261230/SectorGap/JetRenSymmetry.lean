import SectorGap.JetChoice
import LatticeSymm.Data

/-!
# The same change for the full families of test derivatives

Commutation is coefficientwise, including the pullback of derivative
indices in a quarter turn. The occupation prescription on the
massless trajectory uses the very same change.
-/

noncomputable section
open LatticeGap LatticeDag LatticeDag.OneMap LatticeDag.Symmetry
open Recon.Quarter LatticeSymm
namespace SectorGap.LocalOrder.Jets

variable {tr : Trajectory} (R : Renormalization tr)

theorem adjust_quarter (h : QuarterCovariant R) : QuarterCovariant (adjust R) := by
  intro ρ σ d V
  funext i N
  apply Finsupp.ext
  intro γ
  let f := γ.map (Equiv.swap ρ σ)
  have e : R.ren i N (lquarter ρ σ V) γ = sign σ f • quarter ρ σ (R.ren i N V f) :=
    DFunLike.congr_fun (congrFun (congrFun (h ρ σ d V) i) N) γ
  change (adjust R).ren i N (lquarter ρ σ V) γ =
    sign σ f • quarter ρ σ ((adjust R).ren i N V f)
  rw [adjust_apply,e,map_smul,best_quarter d,adjust_apply]

theorem adjust_time (h : TimeFlip R) : TimeFlip (adjust R) := by
  intro V
  funext i N
  apply Finsupp.ext
  intro γ
  have e : R.ren i N (lrefl 3 V) γ = sign 3 γ • refl 3 (R.ren i N V γ) :=
    DFunLike.congr_fun (congrFun (congrFun (h V) i) N) γ
  change (adjust R).ren i N (lrefl 3 V) γ = sign 3 γ • refl 3 ((adjust R).ren i N V γ)
  rw [adjust_apply,e,map_smul,best_refl,adjust_apply]

theorem adjusted_covariant (h : QuarterCovariant R) (t : TimeFlip R) :
    Covariant (adjust R) :=
  (covariant_iff (adjust_quarter R h)).mpr (adjust_time R t)

theorem adjust_sub (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) :
    adjust (R.sub p c hp hc) = (adjust R).sub p c hp hc := rfl

theorem adjust_massless : adjust (Ordered.atZero R) = Ordered.atZero (adjust R) := rfl

theorem adjusted_support (G : Set Label) : Wick.Support (Ordered.atZero (adjust R)) G := by
  rw [← adjust_massless]
  exact symmetric.support (Ordered.atZero R) G

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.adjust_quarter
#print axioms SectorGap.LocalOrder.Jets.adjust_time
#print axioms SectorGap.LocalOrder.Jets.adjusted_covariant
#print axioms SectorGap.LocalOrder.Jets.adjust_sub
#print axioms SectorGap.LocalOrder.Jets.adjust_massless
#print axioms SectorGap.LocalOrder.Jets.adjusted_support
