import EnergyPair.Buffer
import XuGap.EuclideanTotal
import EnergyPair.WordGram
import XuGap.PointTurn

/-!
Recover the actual heat-buffered compact product, then pass from
the original exterior words to arbitrary vectors and undo the buffers.
No energy projection is inserted between the two factors.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}


def warmInput (J : JointSpectrum H) (A : CoreField J.resolution.smooth) : H →ₗ[ℂ] H :=
  J.resolution.smooth.subtype.comp (A.act.comp J.buffered)

/-- Closed graph on the input after a single heat buffer. This uses the
formal adjoint on the common domain, without assuming the uncut field bounded. -/
theorem warm_continuous (J : JointSpectrum H) (A : CoreField J.resolution.smooth) :
    Continuous (warmInput J A) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hx hy
  apply sub_eq_zero.mp
  apply J.resolution.dense.eq_zero_of_inner_left (𝕜 := ℂ)
  intro v
  rw [inner_sub_left,sub_eq_zero]
  have ha := hy.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (v:H)))
  have hb := (J.buffer.continuous.continuousAt.tendsto.comp hx).inner
    (𝕜 := ℂ) (tendsto_const_nhds (x := (A.back v:H)))
  change _ = ⟪(A.act (J.buffered x) : H),(v:H)⟫_ℂ
  rw [A.formal]
  apply tendsto_nhds_unique ha
  exact hb.congr' (Eventually.of_forall fun n => (A.formal (J.buffered (u n)) v).symm)

def bufferedProduct (J : JointSpectrum H) (A : CoreField J.resolution.smooth) : H →L[ℂ] H :=
  J.buffer * (⟨warmInput J A,warm_continuous J A⟩ : H →L[ℂ] H)

theorem product_entry (J : JointSpectrum H) (A : CoreField J.resolution.smooth) (x y : H) :
    ⟪x,bufferedProduct J A y⟫_ℂ =
      ⟪(J.buffered x : H),(A.act (J.buffered y) : H)⟫_ℂ :=
  (buffer_hermitian J x (warmInput J A y)).symm

omit [CompleteSpace H] in
theorem buffered_input (J : JointSpectrum H) (c : ℝ) (x : H) :
    J.buffered (J.cut c x) = (J.input c).includeBand (J.buffer x) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (J.cut_comm bufferSymbol_bounded c).eq x

theorem product_corner (J : JointSpectrum H) (A : CoreField J.resolution.smooth) (c : ℝ) :
    J.buffer * A.corner physicalUnit c * J.buffer = compressed (J.cut c) (bufferedProduct J A) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [compressed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← buffer_hermitian,
    ← (J.cut_band c).hermitian,A.corner_value,product_entry,buffered_input,buffered_input,
    show (physicalUnit : ℝ) = 1 from rfl,mul_one]

omit [CompleteSpace H] in
theorem entry_limit {A : ℕ → H →L[ℂ] H} {Q : H →L[ℂ] H}
    (t : Tendsto A atTop (𝓝 Q)) (x y : H) :
    Tendsto (fun n => ⟪x,A n y⟫_ℂ) atTop (𝓝 ⟪x,Q y⟫_ℂ) :=
  tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℂ H y).continuous.tendsto _).comp t)

theorem product_eq {A : CoreField J.resolution.smooth} {m : ℕ} {K : ℝ}
    (g : SliceGrowth (A.corner physicalUnit) m K) :
    bufferedProduct J A = heatLimit J (A.corner physicalUnit) := by
  have h : CoherentSlice J physicalUnit (A.corner physicalUnit) :=
    fun {_ _} _ hc => A.corner_nested physicalUnit hc
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  apply tendsto_nhds_unique _ (entry_limit (heat_limit h g) x y)
  have hit := (tendsto_add_atTop_iff_nat 1).mpr (J.cut_inner (bufferedProduct J A) x y)
  refine hit.congr' (Eventually.of_forall fun n => ?_)
  change ⟪x,compressed (J.cut ((n+1:ℕ):ℝ)) (bufferedProduct J A) y⟫_ℂ = ⟪x,finiteHeat J (A.corner physicalUnit) n y⟫_ℂ
  rw [finiteHeat,product_corner,Nat.cast_add,Nat.cast_one,add_comm (n:ℝ)]

theorem product_limit {A : ℕ → CoreField J.resolution.smooth}
    {m : ℕ} {K : ℝ} {D : ℝ → H →L[ℂ] H}
    (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) m K)
    (h : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (D c))) :
    Tendsto (fun n => bufferedProduct J (A n)) atTop (𝓝 (heatLimit J D)) := by
  have ha (n : ℕ) : CoherentSlice J physicalUnit ((A n).corner physicalUnit) :=
    fun {_ _} _ hc => (A n).corner_nested physicalUnit hc
  exact (uniform_heat ha g h).congr' (Eventually.of_forall fun n => (product_eq (g n)).symm)

/-- Undo the two buffers at any real cutoff, with no assumption on its atoms. -/
theorem recover_corner {A : ℕ → CoreField J.resolution.smooth}
    {m : ℕ} {K : ℝ} {D : ℝ → H →L[ℂ] H}
    (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) m K)
    (h : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (D c)))
    (c : ℝ) (x y : H) :
    ⟪J.read (undoBuffer c) x,heatLimit J D (J.read (undoBuffer c) y)⟫_ℂ =
      ⟪x,D c y⟫_ℂ := by
  apply tendsto_nhds_unique (entry_limit (product_limit g h) _ _)
  refine (entry_limit (h c) x y).congr' (Eventually.of_forall fun n => ?_)
  change _ = ⟪J.read (undoBuffer c) x,bufferedProduct J (A n) (J.read (undoBuffer c) y)⟫_ℂ
  rw [product_entry,J.buffered_cut,J.buffered_cut,(A n).corner_value,
    show (physicalUnit : ℝ) = 1 from rfl,mul_one]

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)


/-- The physical input on the Euclidean spectator words is a matrix
identity. Its two sides use the same word domain, charge and energy. -/
def wordIdentity (C : MultipletChart Z F) (Q : H →L[ℂ] H) (a : V) (m : ℕ) (R : H →L[ℂ] H) : Prop :=
  ∀ l r, ⟪Z.euclideanWord l,Q (Z.euclideanWord r)⟫_ℂ =
    C.point a (J.buffered (Z.euclideanWord l)) (J.buffered (Z.euclideanWord r)) +
    ⟪heat J m (Z.euclideanWord l),R (heat J m (Z.euclideanWord r))⟫_ℂ

theorem word_dense {Q R : H →L[ℂ] H} {a : V} {m : ℕ}
    (w : wordIdentity C Q a m R) (u v : H) :
    ⟪u,Q v⟫_ℂ = C.point a (J.buffered u) (J.buffered v) + ⟪heat J m u,R (heat J m v)⟫_ℂ := by
  let W := range Z.euclideanWord
  have eq (x : H) (hx : x ∈ Submodule.span ℂ W) (y : H) (hy : y ∈ Submodule.span ℂ W) :
      ⟪x,Q y⟫_ℂ = ⟪x,originRead C a y⟫_ℂ + ⟪heat J m x,R (heat J m y)⟫_ℂ := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l,rfl⟩ := hx
        obtain ⟨r,rfl⟩ := hy
        rw [origin_entry]
        exact w l r
      | zero => simp
      | add _ _ _ _ b c =>
        simp only [map_add,inner_add_right,b,c]
        ring
      | smul _ _ _ b =>
        simp only [map_smul,inner_smul_right,b,smul_eq_mul]
        ring
    | zero => simp
    | add _ _ _ _ b c =>
      simp only [map_add,inner_add_left,b,c]
      ring
    | smul _ _ _ b =>
      simp only [map_smul,inner_smul_left,b]
      ring
  obtain ⟨x,hx,xt⟩ := mem_closure_iff_seq_limit.mp (Z.euclidean_total u)
  obtain ⟨y,hy,yt⟩ := mem_closure_iff_seq_limit.mp (Z.euclidean_total v)
  have pt : Tendsto (fun n => C.point a (J.buffered (x n)) (J.buffered (y n)))
      atTop (𝓝 (C.point a (J.buffered u) (J.buffered v))) :=
    (J.buffered_form (Z.fields.form (C.label false a)) 0 xt yt).add
      (J.buffered_form (Z.fields.form (C.label true a)) 0 xt yt)
  have left := xt.inner (𝕜 := ℂ) ((Q.continuous.tendsto _).comp yt)
  have right := pt.add (((heat J m).continuous.tendsto _ |>.comp xt).inner
    (𝕜 := ℂ) ((R.continuous.tendsto _).comp (((heat J m).continuous.tendsto _).comp yt)))
  apply tendsto_nhds_unique _ right
  refine left.congr' (Eventually.of_forall fun n => ?_)
  simpa only [origin_entry] using eq _ (hx n) _ (hy n)

theorem origin_cut (a : V) {c : ℝ} (hc : 0 < c) (x y : H) :
    ⟪x,C.full a c y⟫_ℂ =
      C.point a ((J.input c).includeBand x) ((J.input c).includeBand y) := by
  have e := C.point_entry physicalUnit a c hc x y
  rw [MultipletChart.scaledPoint,show (physicalUnit : ℝ) = 1 from rfl,mul_one] at e
  exact e

theorem origin_coherent (a : V) : CoherentSlice J physicalUnit (C.full a) := by
  have h : C.scaledPoint physicalUnit a = C.full a := by
    funext c
    simp only [MultipletChart.scaledPoint,physicalUnit,mul_one]
  rw [← h]
  intro c d hc hd
  exact C.coherent a physicalUnit hc hd

#print axioms XuGap.EnergyPair.warmInput
#print axioms XuGap.EnergyPair.warm_continuous
#print axioms XuGap.EnergyPair.bufferedProduct
#print axioms XuGap.EnergyPair.product_entry
#print axioms XuGap.EnergyPair.buffered_input
#print axioms XuGap.EnergyPair.product_corner
#print axioms XuGap.EnergyPair.entry_limit
#print axioms XuGap.EnergyPair.product_eq
#print axioms XuGap.EnergyPair.product_limit
#print axioms XuGap.EnergyPair.recover_corner
#print axioms XuGap.EnergyPair.wordIdentity
#print axioms XuGap.EnergyPair.word_dense
#print axioms XuGap.EnergyPair.origin_cut
#print axioms XuGap.EnergyPair.origin_coherent

end XuGap.EnergyPair
