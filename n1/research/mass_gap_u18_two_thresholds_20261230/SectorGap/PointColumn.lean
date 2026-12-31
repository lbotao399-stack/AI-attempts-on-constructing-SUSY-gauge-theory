import SectorGap.FullColumn
import XuGap.ActualCommonRNContinuumFields

/-!
# Recover the point register, including weak continuity

A representative block of a point form need not be continuous away
from its two bands. Compress on both sides. The point pairing of two
single-band vectors reads exactly this corner by the rectangle limit.
-/

noncomputable section
open XuGap Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SectorGap.Register

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : JointSpectrum H) (P : PointForm S.resolution.pieces)

def corner (x : Momentum) (j k : ℕ) : H →L[ℂ] H :=
  S.resolution.band j * P.block x j k * S.resolution.band k

theorem band_pair (x : Momentum) (j k : ℕ) (u v : H) :
    ⟪S.resolution.band j u,P.block x j k (S.resolution.band k v)⟫_ℂ =
      P.read x (piece S j u) (piece S k v) := by
  have ht := P.resolve x (piece S j u) (piece S k v)
  refine tendsto_nhds_unique tendsto_const_nhds
    (ht.congr' ?_)
  filter_upwards [eventually_gt_atTop j,eventually_gt_atTop k] with n hj hk
  change (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
    ⟪S.resolution.band a (S.resolution.band j u),
      P.block x a b (S.resolution.band b (S.resolution.band k v))⟫_ℂ) = _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp only [S.resolution.diagonal,if_true]
    · intro b _ hb
      simp [S.resolution.diagonal,hb]
  · intro a _ ha
    simp [S.resolution.diagonal,ha]

theorem corner_pair (x : Momentum) (j k : ℕ) (u v : H) :
    ⟪u,corner S P x j k v⟫_ℂ = P.read x (piece S j u) (piece S k v) := by
  rw [corner,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← S.band_self,
    band_pair]

theorem corner_on (x : Momentum) (j k : ℕ) (u v : H) :
    ⟪S.resolution.band j u,corner S P x j k (S.resolution.band k v)⟫_ℂ =
      ⟪S.resolution.band j u,P.block x j k (S.resolution.band k v)⟫_ℂ := by
  simp only [corner,ContinuousLinearMap.mul_apply,← S.band_self,
    S.resolution.diagonal,if_true]

theorem corner_cost (x : Momentum) (j k : ℕ) :
    ‖corner S P x j k‖ ≤ P.C * (1+(j:ℝ)+k)^P.m := by
  have h : ‖S.resolution.band j * P.block x j k‖ ≤ ‖P.block x j k‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
      (S.resolution.contract j) (norm_nonneg _)).trans_eq (one_mul _))
  refine (norm_mul_le _ _).trans ((mul_le_mul h (S.resolution.contract k)
    (norm_nonneg _) (norm_nonneg _)).trans ?_)
  rw [mul_one]
  exact P.growth x j k

def point : ActualRNPointRegister S.resolution where
  B := corner S P
  m := P.m
  C := P.C
  nonneg := P.nonneg
  growth := corner_cost S P
  cont j k u v := by
    simp only [corner_pair]
    exact P.continuous _ _

theorem point_read (x : Momentum) (u v : S.resolution.smooth) :
    (point S P).form.read x u v = P.read x u v := by
  refine tendsto_nhds_unique ((point S P).form.resolve x u v)
    ((P.resolve x u v).congr' (Eventually.of_forall fun n => ?_))
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl
    (fun k _ => (corner_on S P x j k u v).symm))

variable {S} {L ι : Type} [Group L] [TopologicalSpace L]
  (Z : ContinuumSector S L ι)

theorem point_adj (i : ι) (x : Momentum) (j k : ℕ) (u v : H) :
    ⟪S.resolution.band j u,corner S (Z.fields.form (Z.fields.conjugate i)) x j k
      (S.resolution.band k v)⟫_ℂ =
    conj ⟪S.resolution.band k v,corner S (Z.fields.form i) x k j (S.resolution.band j u)⟫_ℂ := by
  rw [corner_on,corner_on,band_pair,band_pair,Z.fields.adjoint]
  rfl

theorem point_sample (i : ι) (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ))
    (j k : ℕ) (u v : H) :
    ⟪S.resolution.band j u,col S (Z.fields.smear i f) k (S.resolution.band k v)⟫_ℂ =
    ∫ x, f x * ⟪S.resolution.band j u,corner S (Z.fields.form i) x j k
      (S.resolution.band k v)⟫_ℂ := by
  rw [col_right, col_value]
  simp only [corner_on, band_pair]
  exact Z.fields.sample i f hf (piece S j u) (piece S k v)

def fields : ActualRNContinuumRegister (R := S.resolution) ι where
  parity := Z.fields.parity
  conjugate := Z.fields.conjugate
  involutive := Z.fields.involutive
  same := Z.fields.same
  point i := point S (Z.fields.form i)
  forward i f := full Z (Z.fields.smear i f)
  back i f := full Z (Z.fields.smear i f).reverse
  dagger i f := paired Z (Z.fields.smear i f)
  pointAdj i x j k u v := point_adj Z i x j k u v
  sample i f hf j k u v := point_sample Z i f hf j k u v
  localBand i j f g hf hg ha k v := by
    rw [full_act,full_act,Z.fields.localPair i j f g hf hg ha,actualRNFieldParityScalar]
    split <;> simp

#print axioms SectorGap.Register.band_pair
#print axioms SectorGap.Register.point_read
#print axioms SectorGap.Register.fields

end SectorGap.Register
