import ExactContacts.MarkedLaw

/-!
# The marked and unmarked measures on precisely the same auxiliary lattice
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

theorem vacuum_warm :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ b : Geometry, M ≤ b.n → ∀ β : ℝ,
      0 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ P, (vacuumLaw b P).warmCost β C := by
  obtain ⟨a,p,j,z⟩ := vacuum_floor
  refine ⟨1*upperCost/a,div_pos (mul_pos zero_lt_one upper_pos) p,j,?_⟩
  intro b m β y k P
  refine warm_of_floor _ zero_lt_one p y k ?_ ?_
  · simpa only [one_pow,one_mul] using weight_bare b.even P β
  rw [vacuum_Z]
  exact z b m β y k P

theorem both_warm (v : Marked.Profiles X.d f g) (u : f ≠ 0) (w : g ≠ 0)
    (e : 2*X.d ≤ Q.tr.side i) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ N in atTop,
      0 < Marked.total X i N f g ∧ (marked X i N f g v).warmCost (Q.tr.β i N) C ∧
        (vacuumLaw (X.lattice N) true).warmCost (Q.tr.β i N) D := by
  obtain ⟨C,a,s⟩ := marked_warm
  obtain ⟨D,b,K,j⟩ := vacuum_warm
  refine ⟨C,D,a,b,?_⟩
  filter_upwards [s v u w i e, (size_tends X).eventually_ge_atTop K,running_ceiling X i] with N p m h
  exact ⟨p.1,p.2,j (X.lattice N) m _ (Q.tr.β_nonneg i N) h true⟩

def RealPair (X : Auxiliary Q) (i N : ℕ) (f g : GoT.Test)
    (v : Marked.Profiles X.d f g) (y : ℝ) :=
  (X.Z i N * Q.tr.a N)^2 * (marked X i N f g v).Z y / (vacuumLaw (X.lattice N) true).Z y

theorem realPair_positive (v : Marked.Profiles X.d f g) (p : 0 ≤ y) :
    0 < RealPair X i N f g v y :=
  div_pos (mul_pos (pow_pos (mul_pos (X.Z_pos _ _) (Q.tr.a_pos _)) _)
    ((marked X i N f g v).positive y p)) ((vacuumLaw _ _).positive _ p)

theorem realPair_eq (v : Marked.Profiles X.d f g) (h : 0 < Marked.total X i N f g)
    (d : 2*X.d ≤ Q.tr.side i) :
    X.pair i N f g = (RealPair X i N f g v (Q.tr.β i N):ℂ) := by
  rw [RealPair,marked_total v h,vacuum_Z,pair_value N (aligned_pair X d) v]
  rfl

end TiltLaw

end ExactContacts.Curvature
