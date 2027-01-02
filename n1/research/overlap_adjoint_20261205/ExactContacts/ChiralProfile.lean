import ExactContacts.ChiralColumns

/-!
# Determinant response for the actual folded test pair
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test}

def profileMask (X : Xi.Auxiliary P) (N : ℕ) (f g : GoT.Test)
    (p q : Point (X.size N)) : ℝ :=
  sampleBox (X.size N) (folded X.d f) p.1 * sampleBox (X.size N) (folded X.d g) q.1

def chiralPair (X : Xi.Auxiliary P) (i N : ℕ) (f g : GoT.Test) :=
  chiralIntegral (P.tr.β i N) (profileMask X N f g)

variable (t : Profiles X.d f g) {i : ℕ} (b : 2*X.d ≤ P.tr.side i) (N : ℕ)
include t

theorem mask_nonneg (p q : Point (X.size N)) : 0 ≤ profileMask X N f g p q :=
  mul_nonneg (cell_nonneg t.left _ _) (cell_nonneg t.right _ _)

include b

theorem profile_marked (U : Config (X.size N)) :
    (density X i N f g U).re = pairedColumn (P.tr.β i N) (profileMask X N f g) U := by
  rw [unscaled_density t i N b,sampledPair,reading_sum,one_pow,one_mul,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  simp only [pairedColumn,profileMask,linkEntry,Finset.mul_sum,mul_left_comm (twistedGauge _ _)]

theorem profile_bracket :
    Bracket (chiralPair X i N f g) (total X i N f g) := by
  rw [total,funext (profile_marked t b N)]
  exact chiral_price _ (X.lattice N) _ (mask_nonneg t N)

theorem pair_extraction :
    Tendsto (fun z : ℝ => (X.Z i N * P.tr.a N)^2 * (chiralPair X i N f g z / z^4) /
      (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re) (𝓝[>] 0)
      (𝓝 (X.pair i N f g).re) := by
  rw [pair_value N (aligned_pair X b) t,Complex.ofReal_re]
  exact ((profile_bracket t b N).limits.1.const_mul _).div_const _

end ExactContacts.Marked
