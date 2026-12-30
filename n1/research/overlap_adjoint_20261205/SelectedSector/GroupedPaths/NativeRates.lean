import GroupedPaths.LiftIdentity
import GroupedPaths.Compression

/-! Unweighted matrix estimates used by the compression proof. The constant scale absorbs the three colors. Only the free scalar moments and a plaquette cap enter the product comparison. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
variable {n : ℕ} [NeZero n] {α : ℝ}
variable {Ω : Type} {U : Ω → Config n} {δ : ℝ}
variable {I J K : Type} {X : I → Site n} {Y : J → Site n} {Z : K → Site n}
variable [Fintype I] [Fintype J] [Fintype K]
    {F : LiftTable α X Y} {G : LiftTable α Y Z} {H : LiftTable α X Z}
    {a b : ℝ}
variable {L M N : Type} [Fintype L] [Fintype M] [Fintype N] {t : ℝ}
    (h : WeakChart U δ) (ha : 0 ≤ α) (ht : 1 ≤ t)
    (l : L ≃ I × Fin 3) (m : M ≃ J × Fin 3) (r : N ≃ K × Fin 3)

structure LiftTable.Rates (F : LiftTable α X Y) (t : ℝ) (p q : ℕ) : Prop where
  price : F.bounds LiftKernel.cost (t^p/3)
  moment : F.bounds LiftKernel.first (t^q/3)

theorem LiftTable.Rates.lift {p q : ℕ} (z : F.Rates t p q) :
    Admits α (F.native U l m) (t^p) :=
  (LiftTable.native_cost z.price l m).mono (le_of_eq (by ring))

include h ha ht in
theorem LiftTable.product.price {p q i j k : ℕ} (e : F.product G H)
    (f : F.Rates t p i) (g : G.Rates t q j) (le : i+j ≤ k) :
    Admits α (fun u => F.native U l m u * G.native U m r u - H.native U l r u)
      (δ*t^k) := by
  apply (e.native_defect ha h f.moment g.moment l m r).mono
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht le) h.nn
  rw [pow_add] at hs
  have tp := zero_lt_one.trans_le ht
  have dp := h.nn
  linarith only [hs, show 0 ≤ δ*t^i*t^j by positivity]

include h ha ht in
theorem LiftTable.product.reverse {p q i j k : ℕ} (e : F.product G H)
    (f : F.Rates t p i) (g : G.Rates t q j) (le : i+j ≤ k) :
    Admits α (fun u => H.native U l r u - F.native U l m u * G.native U m r u)
      (δ*t^k) :=
  ((e.price h ha ht l m r f g le).neg ha).congr (fun _ => neg_sub _ _)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.LiftTable.Rates
#print axioms XuGap.GroupedPaths.LiftTable.Rates.lift
#print axioms XuGap.GroupedPaths.LiftTable.product.price
#print axioms XuGap.GroupedPaths.LiftTable.product.reverse
