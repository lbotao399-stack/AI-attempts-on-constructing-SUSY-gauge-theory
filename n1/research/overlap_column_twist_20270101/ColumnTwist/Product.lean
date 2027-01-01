import ColumnTwist.AtBra
import PairedWords.Separate

/-! Products of separately ordered fields. Localization is on the unrotated inputs. The character condition on the centred word requires no rotated support calculation. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 PairedWords LatticeCharacter
open OrderedIndex LatticeDag.Ordered
open LatticeGap (Obs Raw polyAt)
namespace ColumnTwist

open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n]
  {J : Type} {s : J → Set (Site n)} {P : J → Obs n} {w : List J}

theorem product_at (p : ∀ j ∈ w, P j ∈ localized (s j))
    (h : w.Pairwise (fun a b => Disjoint (s a) (s b))) (z : ℂ)
    (e : twist n Complex.I (w.map P).prod = z • (w.map P).prod)
    (K : Mat (State (Slot n))) :
    (vacuumF n).vacuum (turn (readObs (vacuumF n) true
      (w.map fun j => order (P j)).prod) * K) =
      z * (vacuumF n).vacuum (readObs (vacuumF n) true
        (w.map fun j => order (P j)).prod * K) := by
  rw [← split_order p h,rotate_contact,e,map_smul,map_smul,
    smul_mul_assoc,map_smul,smul_eq_mul]

theorem killed (p : ∀ j ∈ w, P j ∈ localized (s j))
    (h : w.Pairwise (fun a b => Disjoint (s a) (s b)))
    {z : ℂ} (e : twist n Complex.I (w.map P).prod = z • (w.map P).prod) (u : z ≠ 1)
    {K : Mat (State (Slot n))} (k : turn K = K) :
    (vacuumF n).vacuum (readObs (vacuumF n) true
        (w.map fun j => order (P j)).prod * K) = 0 := by
  by_contra v
  apply u
  apply (mul_eq_right₀ v).mp
  rw [← product_at p h z e]
  have f (M : Mat (State (Slot n))) :
      (vacuumF n).vacuum (turn M * K) = (vacuumF n).vacuum (M * K) := by
    have a := fixed_read (M * K) occupation
    rw [map_mul,k] at a
    exact a
  exact f _

end ColumnTwist

#print axioms ColumnTwist.product_at
#print axioms ColumnTwist.killed
