import XuGap.ActualStationaryAPTriangle948
import XuGap.ActualStationaryWeightedGramProduct948

/-! Same actual AP matrix source after per-entry shortest spin
phase stripping. Unlike true reflected diagonal cut, this is only
an approximately multiplicative map. The exact triangle error has
one global exponential price in weighted row and column norm. -/
noncomputable section
namespace XuGap.ActualStationaryAPStripProduct948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAPSpinCocycle948 XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualStationaryAPTriangle948 XuGap.ActualStationaryReflectedEndpoint948
open XuGap.ActualStationaryWeightedGramProduct948
variable {n:ℕ} [NeZero n]

def tau (ap:Fin 4→Bool) (s:Slot n→Slot n→Index) (i j:Slot n):ℂ:=originalAPSign ap i.1 (s i j)
def strip (ap:Fin 4→Bool) (s:Slot n→Slot n→Index) (A:Op n):Op n:=fun i j=>(tau ap s i j)⁻¹*A i j
def w (s:Slot n→Slot n→Index) (a:ℝ) (i j:Slot n):ℝ:=Real.exp (a*(indexNatLength (s i j):ℝ))

theorem tau_norm (ap:Fin 4→Bool) (s:Slot n→Slot n→Index) (i j:Slot n):‖tau ap s i j‖=1:=by
  unfold tau originalAPSign
  exact apSign_norm _ _ _

theorem strip_norm (ap:Fin 4→Bool) (s:Slot n→Slot n→Index) (A:Op n) (i j:Slot n):
    ‖strip ap s A i j‖=‖A i j‖:=by simp [strip,norm_mul,norm_inv,tau_norm]

theorem strip_product_difference (ap:Fin 4→Bool) (s:Slot n→Slot n→Index)
    (ends:∀ i j,physicalEndpoint i.1 (s i j)=j.1) (A B:Op n) (i k:Slot n):
    (strip ap s (A*B)-strip ap s A*strip ap s B) i k=
      ∑ j,strip ap s A i j*strip ap s B j k*(trianglePhase ap i.1 (s i j) (s j k) (s i k)-1):=by
  change (tau ap s i k)⁻¹*(∑ j,A i j*B j k)-
    (∑ j,strip ap s A i j*strip ap s B j k)=_
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h1:tau ap s i j≠0:=norm_ne_zero_iff.mp (by rw [tau_norm];norm_num)
  have h2:tau ap s j k≠0:=norm_ne_zero_iff.mp (by rw [tau_norm];norm_num)
  have h3:tau ap s i k≠0:=norm_ne_zero_iff.mp (by rw [tau_norm];norm_num)
  have ht:trianglePhase ap i.1 (s i j) (s j k) (s i k)=
      tau ap s i j*tau ap s j k*(tau ap s i k)⁻¹:=by
    unfold trianglePhase tau
    rw [ends]
  rw [ht]
  unfold strip
  field_simp [h1,h2,h3]
  ring

theorem strip_product_cost (ap:Fin 4→Bool) (s:Slot n→Slot n→Index)
    (ends:∀ i j,physicalEndpoint i.1 (s i j)=j.1)
    (short:∀ i j r,physicalEndpoint i.1 r=j.1→indexNatLength (s i j) ≤ indexNatLength r)
    (A B:Op n) (a b:ℝ) (hb:0≤b) (hab:b<a) (i k:Slot n):
    cost (w s b) (strip ap s (A*B)-strip ap s A*strip ap s B) i k≤
      2*Real.exp (-(a-b)*(n:ℝ)/2)*(∑ j,cost (w s a) A i j*cost (w s a) B j k):=by
  let q:=2*Real.exp (-(a-b)*(n:ℝ)/2)
  unfold cost
  rw [strip_product_difference ap s ends A B i k]
  calc
    _≤w s b i k*(∑ j,‖strip ap s A i j*strip ap s B j k*(trianglePhase ap i.1 (s i j) (s j k) (s i k)-1)‖):=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
    _=∑ j,w s b i k*‖strip ap s A i j*strip ap s B j k*(trianglePhase ap i.1 (s i j) (s j k) (s i k)-1)‖:=by rw [Finset.mul_sum]
    _≤∑ j,q*((w s a i j*‖A i j‖)*(w s a j k*‖B j k‖)):=by
      apply Finset.sum_le_sum
      intro j _
      have he:physicalEndpoint i.1 (s i j+s j k)=k.1:=by rw [←physical_endpoint_add,ends,ends]
      have hshort:=short i k (s i j+s j k) he
      have hdist:(indexNatLength (s i k):ℝ)≤(indexNatLength (s i j):ℝ)+indexNatLength (s j k):=by
        exact_mod_cast hshort.trans (index_length_add_le (s i j) (s j k))
      have hExp:w s b i k≤Real.exp (b*((indexNatLength (s i j):ℝ)+indexNatLength (s j k))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hb)
      let C:=strip ap s A i j*strip ap s B j k*(trianglePhase ap i.1 (s i j) (s j k) (s i k)-1)
      calc
        _≤Real.exp (b*((indexNatLength (s i j):ℝ)+indexNatLength (s j k)))*‖C‖ :=
          mul_le_mul_of_nonneg_right hExp (norm_nonneg _)
        _=‖C‖*Real.exp (b*((indexNatLength (s i j):ℝ)+indexNatLength (s j k))):=mul_comm _ _
        _≤q*(‖strip ap s A i j‖*Real.exp (a*(indexNatLength (s i j):ℝ)))*
              (‖strip ap s B j k‖*Real.exp (a*(indexNatLength (s j k):ℝ))) :=
          triangle_phase_error ap i.1 (s i j) (s j k) (s i k) (he.trans (ends i k).symm)
            hshort a b _ _ hab le_rfl le_rfl _ _
        _=_:=by rw [strip_norm,strip_norm];unfold w;ring
    _=_:=by rw [←Finset.mul_sum]

theorem strip_product_bound (ap:Fin 4→Bool) (s:Slot n→Slot n→Index)
    (ends:∀ i j,physicalEndpoint i.1 (s i j)=j.1)
    (short:∀ i j r,physicalEndpoint i.1 r=j.1→indexNatLength (s i j) ≤ indexNatLength r)
    (A B:Op n) (a b C D:ℝ) (hb:0≤b) (hab:b<a) (hC:0≤C) (hD:0≤D)
    (hA:bound (w s a) A C) (hB:bound (w s a) B D):
    bound (w s b) (strip ap s (A*B)-strip ap s A*strip ap s B)
      (2*Real.exp (-(a-b)*(n:ℝ)/2)*(C*D)):=by
  let q:=2*Real.exp (-(a-b)*(n:ℝ)/2)
  have hq:0≤q:=by dsimp [q]; positivity
  have ha (i j:Slot n):0≤cost (w s a) A i j:=mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hb' (i j:Slot n):0≤cost (w s a) B i j:=mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  constructor
  · intro i
    calc
      _≤∑ k,q*(∑ j,cost (w s a) A i j*cost (w s a) B j k):=
        Finset.sum_le_sum fun k _=>strip_product_cost ap s ends short A B a b hb hab i k
      _=q*(∑ j,cost (w s a) A i j*(∑ k,cost (w s a) B j k)):=by
        rw [←Finset.mul_sum,Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _≤q*(∑ j,cost (w s a) A i j*D):=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hB.1 j) (ha i j)) hq
      _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA.1 i) hD) hq
  · intro k
    calc
      _≤∑ i,q*(∑ j,cost (w s a) A i j*cost (w s a) B j k):=
        Finset.sum_le_sum fun i _=>strip_product_cost ap s ends short A B a b hb hab i k
      _=q*(∑ j,(∑ i,cost (w s a) A i j)*cost (w s a) B j k):=by
        rw [←Finset.mul_sum,Finset.sum_comm];simp_rw [Finset.sum_mul]
      _≤q*(∑ j,C*cost (w s a) B j k):=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (hA.2 j) (hb' j k)) hq
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB.2 k) hC) hq

end XuGap.ActualStationaryAPStripProduct948
end
#print axioms XuGap.ActualStationaryAPStripProduct948.strip_product_difference
#print axioms XuGap.ActualStationaryAPStripProduct948.strip_product_cost
#print axioms XuGap.ActualStationaryAPStripProduct948.strip_product_bound
