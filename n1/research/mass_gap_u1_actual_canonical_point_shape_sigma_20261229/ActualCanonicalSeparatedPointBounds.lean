import XuGap.ActualCanonicalSeparatedReadCut
import XuGap.RealCutoff
import XuGap.ActualCenterPointTransport
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 {T:SeparatedFields J S.resolution.pieces m C b} {l:List J}
 (W:ActualCanonicalSeparatedFamily S T l)
theorem actualCanonicalPoint_translate (x y:Momentum) (u v:S.resolution.smooth):
    (actualCanonicalPointForm W).read (x+y) (S.translate y u) (S.translate y v)=
      (actualCanonicalPointForm W).read x u v:=by
  change actualCanonicalReadZero W (S.translate (-(x+y)) (S.translate y u))
    (S.translate (-(x+y)) (S.translate y v))=
      actualCanonicalReadZero W (S.translate (-x) u) (S.translate (-x) v)
  have h(w:S.resolution.smooth):S.translate (-(x+y)) (S.translate y w)=S.translate (-x) w:=by
    apply Subtype.ext
    change S.move (-(x+y)) (S.move y w)=S.move (-x) w
    rw [←ContinuousLinearMap.mul_apply,←S.move_add,show -(x+y)+y=-x by abel]
  rw [h,h]
theorem actualCanonicalPoint_integer (n:ℕ):
    physicalPoint (actualCanonicalPointForm W) (n+1:ℕ) 0=W.U n:=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [physicalPoint_element]
  change actualCanonicalReadZero W (S.translate (-0) ((S.input (n+1:ℕ)).includeBand u))
    (S.translate (-0) ((S.input (n+1:ℕ)).includeBand v))=_
  simp only [neg_zero,actualTranslate_zero_core]
  have h (v:H):(S.input (n+1:ℕ)).includeBand v=(S.resolution.input (n+1)).includeBand v:=by
    apply Subtype.ext
    rw [actualCanonicalCut_input S]
    rfl
  rw [h,h,actualCanonicalReadZero_cut W]
theorem actualCanonicalPoint_bound {e:ℝ} (he:0≤e) (x:Momentum):
    ‖physicalPoint (actualCanonicalPointForm W) e x‖≤W.const*3^W.degree*(1+e)^W.degree:=by
  let n:=⌊e⌋₊
  have hN:e≤((n+1:ℕ):ℝ):=by
    simpa only [n,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one e).le
  rw [actualCenterPoint_transport _ (actualCanonicalPoint_translate W)]
  have hT:=S.transport_bound x (physicalPoint (actualCanonicalPointForm W) e 0)
  refine hT.trans ?_
  rw [←physicalPoint_nested (actualCanonicalPointForm W) hN 0,actualCanonicalPoint_integer W n]
  have hP:‖compressed (S.cut e) (W.U n)‖≤‖W.U n‖:=by
    unfold compressed
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (S.cut_band e).contraction).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.cut_band e).contraction)))
  refine (hP.trans (W.bound n)).trans ?_
  have hn:(n:ℝ)≤e:=Nat.floor_le he
  have hE:2+(n:ℝ)≤3*(1+e):=by linarith
  calc
    _≤W.const*(3*(1+e))^W.degree:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hE _) W.nonneg
    _=_:=by rw [mul_pow,mul_assoc]
#print axioms XuGap.actualCanonicalPoint_translate
#print axioms XuGap.actualCanonicalPoint_integer
#print axioms XuGap.actualCanonicalPoint_bound
end XuGap
