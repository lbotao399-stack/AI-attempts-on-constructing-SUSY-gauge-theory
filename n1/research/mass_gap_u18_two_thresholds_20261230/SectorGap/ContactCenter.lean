import SectorGap.ContactPoly
import LatticeDag.Ordered.Mean

/-!
# Exact cancellation after centering

Each field is ordered separately. Products retain every contraction
between different fields, even for overlapping test functions.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 GoT LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered
open Filter
namespace SectorGap.LocalOrder

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)

theorem centre_of_removed (hv : vac tr i N ≠ 0) {V : Label}
    (f : Test) (h : Removed (R.smear i N V f)) (U : Config (tr.size i N)) :
    fieldAO R i N V f U = R.field i N V f U := by
  obtain ⟨c,e⟩ := h
  have m : meanO R i N V f = expect (tr.β i N) (tr.m i N) (R.smear i N V f) - c := by
    have eq : (fun U => order (R.smear i N V f U)) =
        (R.smear i N V f - c • (1 : Config (tr.size i N) → Obs (tr.size i N))) := funext e
    rw [meanO,eq]
    exact expect_centred hv (Compact.good_smear R i N V f) c
  rw [fieldAO,Renormalization.field,e,m,map_sub,Algebra.algebraMap_eq_smul_one c,
    sub_sub_sub_cancel_right]

theorem centre (hv : vac tr i N ≠ 0) {V : Label} (h : V ∈ Label.dim 8)
    (f : Test) (U : Config (tr.size i N)) :
    fieldAO R i N V f U = R.field i N V f U :=
  centre_of_removed R i N hv f (low_smear R i N h f) U

theorem of_removed (hv : vac tr i N ≠ 0) (w : Word)
    (h : ∀ p ∈ w, Removed (R.smear i N p.1 p.2)) :
    Xi.corrA R i N w = corrAO R i N w := by
  unfold Xi.corrA corrAO
  apply congrArg
  funext U
  congr 1
  exact List.map_congr_left (fun p hp => (centre_of_removed R i N hv p.2 (h p hp) U).symm)

theorem correlation (hv : vac tr i N ≠ 0) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim 8) :
    Xi.corrA R i N w = corrAO R i N w :=
  of_removed R i N hv w (fun p hp => low_smear R i N (h p hp) p.2)

def scalar (i N : ℕ) (V : Label) (f : Test) : ℂ :=
  expect (tr.β i N) (tr.m i N) (R.smear i N V f)

theorem same (hv : vac tr i N ≠ 0) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim 8) :
    wordVal R (scalar R) i N w = wordO R (meanO R) i N w :=
  correlation R i N hv w h

theorem low_bridge (hv : ∀ᶠ i in atTop, ∀ᶠ N in atTop, vac tr i N ≠ 0) :
    ContactIsLower (↑(Label.dim 8)) R (scalar R) R (meanO R) := by
  refine ⟨fun _ => 0,hv.mono fun i hi 𝓥 n δ M η h𝓥 _ hη => ?_⟩
  refine hi.mono fun N hn w hw => ?_
  rw [same R i N hn w (fun p hp => h𝓥 _ (hw.label p hp)),sub_self,norm_zero]
  exact hη.le

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.centre_of_removed
#print axioms SectorGap.LocalOrder.centre
#print axioms SectorGap.LocalOrder.of_removed
#print axioms SectorGap.LocalOrder.correlation
#print axioms SectorGap.LocalOrder.same
#print axioms SectorGap.LocalOrder.low_bridge
