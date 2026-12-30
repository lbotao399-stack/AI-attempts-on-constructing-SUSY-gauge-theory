import PegClaim
import Recon.Proof.PointPairing

/-!
# Time ordering and the reflected Euclidean concatenation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

theorem reflected (x : E4) (μ : Fin 4) :
    (if μ = 0 then (FieldNodes.flip x 0 : ℂ) * Complex.I else (FieldNodes.flip x μ : ℂ)) =
      conj (if μ = 0 then (x 0 : ℂ) * Complex.I else (x μ : ℂ)) := by
  by_cases h : μ = 0
  · subst μ
    simp [FieldNodes.flip,e0]
    ring
  · simp [FieldNodes.flip,e0,h,Ne.symm h]

theorem join_euclid {k m : ℕ} (x : Fin k → E4) (y : Fin m → E4) :
    euclid (joined x y) = Fin.append (Wedge.bra (euclid x)) (euclid y) := by
  funext i μ
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [euclid,joined,Fin.append_left,Wedge.bra]
    exact reflected _ _
  · simp only [euclid,joined,Fin.append_right]

theorem ordered {n : ℕ} {z : Fin n → E4} (hz : euclid z ∈ tube n) :
    ∀ i j, i < j → z i 0 < z j 0 := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i j
    induction j using Fin.induction with
    | zero => intro h; exact (not_lt_of_ge (Fin.zero_le i) h).elim
    | succ j ih =>
      intro h
      have d := (hz j.castSucc j.succ rfl).1
      simp only [euclid,if_true,Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,
        sub_pos] at d
      rcases (show i ≤ j.castSucc from Nat.le_of_lt_succ (show i.val < j.val + 1 from h)).eq_or_lt with e|e
      · rwa [e]
      · exact (ih e).trans d

theorem join_ordered {k m : ℕ} {x : Fin k → E4} {y : Fin m → E4}
    (hx : euclid x ∈ tubeP k) (hy : euclid y ∈ tubeP m) :
    ∀ i j, i < j → joined x y i 0 < joined x y j 0 := by
  apply ordered
  rw [join_euclid]
  exact Recon.Pairing.pair_tube hx hy

#print axioms PointProfiles.reflected
#print axioms PointProfiles.join_euclid
#print axioms PointProfiles.ordered
#print axioms PointProfiles.join_ordered
end PointProfiles
