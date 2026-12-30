import SignedRows.Routed
import SignedRows.LayerTable

/-! The charged radius controls precisely the stored link anchors used by an entire length class. It also controls its opposite endpoint. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]
variable {Ω I J K : Type} {α : ℝ} {U : Ω → Config m}
  {x y z : Site m} {A B : Entry Ω α}

def inLayer (α : ℝ) (x : Site m) (k : ℕ) (y : Site m) : Prop :=
  α * (nativeSupDist (anchor x) (anchor y):ℝ) < (k:ℝ)+1

theorem rooted (ha : 0 ≤ α) (u : Site m) (p : A.Path) (q : List Step)
    (v : (q.length:ℝ) ≤ A.length p)
    (e : nativeSupDist (anchor x) (anchor u) ≤ q.length) :
    inLayer α x (lengthClass A p) u := by
  have l : (nativeSupDist (anchor x) (anchor u):ℝ) ≤ A.length p :=
    (Nat.cast_le.mpr e).trans v
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left l ha) (Nat.lt_floor_add_one _)

theorem routed.layer_local (a : routed U x y A) (ha : 0 ≤ α) (k : ℕ) (u v : Ω)
    (e : ∀ l : Link m, inLayer α x k l.1 → U u l = U v l) :
    layer A u k = layer A v k := by
  apply tsum_congr
  intro p
  have cp : lengthClass A p.val = k := p.property
  rcases a p.val with zero|⟨r,t,_,_,ar,at',h⟩
  · exact (zero u).trans (zero v).symm
  apply h
  intro l hl
  apply e
  rw [← cp]
  rcases List.mem_append.mp hl with h|h
  · exact rooted ha _ _ r ar (link_radius x r l h).1
  · exact rooted ha _ _ t at' (link_radius x t l h).1

theorem routed.layer_end (a : routed U x y A) (ha : 0 ≤ α) (k : ℕ) (u : Ω)
    (h : layer A u k ≠ 0) : inLayer α x k y := by
  by_contra hn
  apply h
  unfold layer
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro p
  have cp : lengthClass A p.val = k := p.property
  rcases a p.val with zero|⟨r,_,er,_,ar,_,_⟩
  · exact zero u
  rw [← cp, ← er] at hn
  exact (hn (rooted ha _ _ r ar (route_radius _ _))).elim

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.inLayer
#print axioms XuGap.SignedRows.rooted
#print axioms XuGap.SignedRows.routed.layer_local
#print axioms XuGap.SignedRows.routed.layer_end
