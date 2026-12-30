import PhysicalSector.GridWindow
import PhysicalSector.FixedWords

/-! Compare only the actual sizes, the profiles and the scalar
coefficient of A. The integrals are identified by the grid calculation. -/
noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01
namespace PhysicalSector

variable {P : Programme} {X : Auxiliary P} {fam : CouplingFamily} {G : Grids}
    {u : Bare fam} {x : ℝ} {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}

theorem same_grid {n m n' m' : ℕ} [NeZero n] [NeZero m] [NeZero n'] [NeZero m']
    (e : n = n') (d : m = m') (a : ℝ) (f g : Test) :
    gridPair n m a f g = gridPair n' m' a f g ∧ gridVac n m = gridVac n' m' := by
  subst n' m'
  exact ⟨rfl, rfl⟩

def Grids.agrees (G : Grids) (X : Auxiliary P) (x : ℝ) (p c : ℕ → ℕ) : Prop :=
  X.f = G.f ∧ X.g = G.g ∧ (∀ N, X.size N = (G.lattice (c N)).n) ∧
    ∃ q > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop, q * (G.Z (p i) (c N) x)^2 ≤ (X.Z i N)^2

theorem Grids.pair (hx : x ∈ fam.I)
    (e : BoundsSplit.massless P.tr = BoundsSplit.massless ((fam.tr x).sub p c hp hc))
    (a : G.agrees X x p c) (low : ∃ b > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      b ≤ G.reading u (p i) (c N) x) : LatticeDag.Xi.TwistedPair X := by
  obtain ⟨ef, eg, size, q, hq, scalar⟩ := a
  obtain ⟨b, hb, low⟩ := low
  refine ⟨q*b, mul_pos hq hb, ?_⟩
  filter_upwards [scalar, low] with i hi li
  filter_upwards [hi, li] with N hcN lN
  have h := magnetic_positive (X.lattice N) (P.tr.β i N)
  refine ⟨h, (le_div_iff₀ h).mp ?_⟩
  rw [← grid_ratio X i N]
  have n : P.tr.size i N = (fam.tr fam.lo).size (p i) (c N) :=
    (congrArg (fun t : Trajectory => t.size i N) e).trans (size_common fam x fam.lo _ _)
  have s : P.tr.a N = (fam.tr fam.lo).a (c N) :=
    (congrArg (fun t : Trajectory => t.a N) e).trans (congrFun (fam.a_common x fam.lo) _)
  have t : P.tr.β i N = (fam.tr x).β (p i) (c N) := congrArg (fun tr : Trajectory => tr.β i N) e
  obtain ⟨r,v⟩ := same_grid n (size N) (P.tr.a N) X.f X.g
  rw [r, v, ef, eg, s, t, ← u.bare _ _ x hx]
  rw [Grids.reading, mul_div_assoc] at lN
  refine (mul_le_mul_of_nonneg_left lN hq.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcN (pos_of_mul_pos_right (hb.trans_le lN) (sq_nonneg _)).le

#print axioms PhysicalSector.same_grid
#print axioms PhysicalSector.Grids.agrees
#print axioms PhysicalSector.Grids.pair
end PhysicalSector
