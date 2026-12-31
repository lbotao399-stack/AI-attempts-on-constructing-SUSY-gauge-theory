import SectorGap.FullColumn
import XuGap.ActualCommonRNMomentumRegister

/-!
# A reducing band for each physical charge

Low energy invariance alone gives only a triangular matrix. Apply the
same theorem to its adjoint to obtain a reducing cut, then take successive
differences. The recovered energy resolution is the original one.
-/

noncomputable section
open XuGap Filter
open scoped InnerProductSpace
namespace SectorGap.Register

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} {L ι : Type} [Group L] [TopologicalSpace L]
  (Z : ContinuumSector S L ι)

def Stays (S : JointSpectrum H) (A : Module.End ℂ S.resolution.smooth) : Prop :=
  ∀ e : ℝ, 0 ≤ e → ∀ v : S.resolution.smooth, S.cut e v = (v:H) →
    S.cut e (A v) = (A v:H)

variable (F : CoreField S.resolution.smooth)
    (h : Stays S F.act) (hb : Stays S F.back)

include h hb in
theorem cut_act (e : ℝ) (he : 0 ≤ e) (x : S.resolution.smooth) :
    S.cut e (F.act x) = (F.act ((S.input e).includeBand x) : H) := by
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_left (𝕜 := ℂ)
  intro y
  let u := (S.input e).includeBand x
  let v := (S.input e).includeBand y
  have hu : S.cut e (F.act u) = (F.act u : H) := h e he u ((S.cut_band e).idem x)
  have hv : S.cut e (F.back v) = (F.back v : H) := hb e he v ((S.cut_band e).idem y)
  rw [inner_sub_left,sub_eq_zero,(S.cut_band e).hermitian]
  change ⟪(F.act x : H),(v:H)⟫_ℂ = ⟪(F.act u : H),(y:H)⟫_ℂ
  conv => rhs; rw [← hu,(S.cut_band e).hermitian]
  change _ = ⟪(F.act u : H),(v:H)⟫_ℂ
  rw [F.formal,F.formal]
  change _ = ⟪S.cut e x,(F.back v:H)⟫_ℂ
  rw [(S.cut_band e).hermitian,hv]

include h hb in
theorem slice_act (n : ℕ) (x : S.resolution.smooth) :
    S.resolution.slice n (F.act x) =
      (F.act (∑ j ∈ Finset.range n,piece S j x) : H) := by
  rcases n.eq_zero_or_pos with hn|hn
  · subst n
    simp [UnitResolution.slice]
  have hi : (S.input n).includeBand x = ∑ j ∈ Finset.range n,piece S j x := by
    apply Subtype.ext
    change S.cut n x = _
    simp only [S.intervals n hn,UnitResolution.slice,ContinuousLinearMap.sum_apply,
      Submodule.coe_sum,piece]
  rw [← hi,← S.intervals n hn]
  exact cut_act F h hb n (Nat.cast_nonneg _) x

include h hb in
theorem band_act (k : ℕ) (x : S.resolution.smooth) :
    S.resolution.band k (F.act x) = (F.act (piece S k x) : H) := by
  have d := slice_act F h hb (k+1) x
  have c := slice_act F h hb k x
  simp only [UnitResolution.slice,Finset.sum_range_succ,ContinuousLinearMap.add_apply,
    map_add,Submodule.coe_add] at d
  unfold UnitResolution.slice at c
  rw [c] at d
  exact add_left_cancel d

include h hb in
theorem single_band (j k : ℕ) :
    S.resolution.band k * col S F j = if j = k then col S F j else 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.mul_apply,col_value,band_act F h hb]
  by_cases e : j = k
  · subst k
    have d : piece S j (piece S j v) = piece S j v := by
      apply Subtype.ext
      simp [piece,S.resolution.diagonal]
    rw [d,if_pos rfl,col_value]
  · have d : piece S k (piece S j v) = 0 := by
      apply Subtype.ext
      simp [piece,S.resolution.diagonal,Ne.symm e]
    rw [d,if_neg e,map_zero]
    rfl

include h hb in
def diagonal : ActualRNDiagonalRegister S.resolution where
  col := col S F
  m := (full Z F).m
  K := (full Z F).K
  nonneg := (full Z F).Knonneg
  bound := (full Z F).Kbound
  diagonal := single_band F h hb

theorem diagonal_act : (diagonal Z F h hb).act = F.act := by
  apply LinearMap.ext
  intro x
  apply actualRNSmooth_ext_band
  intro k
  rw [ActualRNDiagonalRegister.band,band_act F h hb]
  exact (col_right S F k x).trans (col_value S F k x)

def chargeField (i : Fin 2) : CoreField S.resolution.smooth :=
  ⟨Z.fields.susy.Q i,Z.fields.susy.bar i,Z.fields.susy.adj i⟩

theorem qStays (i : Fin 2) : Stays S (Z.fields.susy.Q i) :=
  fun _ he _ hx => (Z.fields.susy.preserve Z.energy he hx i).1

theorem bStays (i : Fin 2) : Stays S (Z.fields.susy.bar i) :=
  fun _ he _ hx => (Z.fields.susy.preserve Z.energy he hx i).2

def Q (i : Fin 2) : ActualRNDiagonalRegister S.resolution :=
  diagonal Z (chargeField Z i) (qStays Z i) (bStays Z i)

def B (i : Fin 2) : ActualRNDiagonalRegister S.resolution :=
  diagonal Z (chargeField Z i).reverse (bStays Z i) (qStays Z i)

theorem q_act (i : Fin 2) : (Q Z i).act = Z.fields.susy.Q i :=
  diagonal_act Z (chargeField Z i) (qStays Z i) (bStays Z i)

theorem b_act (i : Fin 2) : (B Z i).act = Z.fields.susy.bar i :=
  diagonal_act Z (chargeField Z i).reverse (bStays Z i) (qStays Z i)

theorem p_act (μ : Fin 4) : (actualRNMomentumRegister S μ).act = Z.fields.susy.P μ := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact smul_right_injective H Complex.I_ne_zero
    (((actualRNMomentumRegister_generator S μ).derivative x).unique (Z.momentum μ x))

#print axioms SectorGap.Register.band_act
#print axioms SectorGap.Register.q_act
#print axioms SectorGap.Register.b_act
#print axioms SectorGap.Register.p_act

end SectorGap.Register
