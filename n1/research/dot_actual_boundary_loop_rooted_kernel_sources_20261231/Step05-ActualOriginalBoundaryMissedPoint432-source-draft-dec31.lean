import OriginalActualRepairCompactAngle851
import OriginalActualNativeQuaternionChord851
import Mathlib.Tactic

/-! Exact finite SU2 missed-point pigeonhole for original boundary
ratio cover. Concrete S3 candidate patch of (M+1)^3 unit quaternions,
not arbitrary assumed holes. Boundary bins and source Lipschitz
bound remain literal rectangular-mesh supply. -/
namespace XuGap.ActualRepairCompactAngle851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeQuaternionChord851 ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section

def actualMissedPointCoord432 (M:ℕ)(i:Fin (M+1)):ℝ:=
  ((i.val:ℝ)/(M:ℝ)-1/2)/4

theorem actualMissedPointCoordBound432 (M:ℕ)(hM:0<M)(i:Fin (M+1)):
    |actualMissedPointCoord432 M i|≤1/8:=by
  have hM':(0:ℝ)<M:=by exact_mod_cast hM
  have hi:(i.val:ℝ)≤(M:ℝ):=by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have h0:0≤(i.val:ℝ)/(M:ℝ):=by positivity
  have h1:(i.val:ℝ)/(M:ℝ)≤1:=(div_le_one hM').mpr hi
  unfold actualMissedPointCoord432
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def actualMissedPointQuat432 (M:ℕ)(hM:0<M)(i:Fin 3→Fin (M+1)):SU2:=by
  let b:=actualMissedPointCoord432 M (i 0)
  let c:=actualMissedPointCoord432 M (i 1)
  let d:=actualMissedPointCoord432 M (i 2)
  have hb:=abs_le.mp (actualMissedPointCoordBound432 M hM (i 0))
  have hc:=abs_le.mp (actualMissedPointCoordBound432 M hM (i 1))
  have hd:=abs_le.mp (actualMissedPointCoordBound432 M hM (i 2))
  change -(1/8:ℝ)≤b ∧ b≤1/8 at hb
  change -(1/8:ℝ)≤c ∧ c≤1/8 at hc
  change -(1/8:ℝ)≤d ∧ d≤1/8 at hd
  have h0:0≤1-b^2-c^2-d^2:=by
    nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d,
      mul_nonneg (by linarith [hb.1]:0≤b+1/8) (by linarith [hb.2]:0≤1/8-b),
      mul_nonneg (by linarith [hc.1]:0≤c+1/8) (by linarith [hc.2]:0≤1/8-c),
      mul_nonneg (by linarith [hd.1]:0≤d+1/8) (by linarith [hd.2]:0≤1/8-d)]
  exact unitQuat (Real.sqrt (1-b^2-c^2-d^2)) b c d (by
    rw [Real.sq_sqrt h0];ring)

theorem actualMissedPointQuatLower432 (M:ℕ)(hM:0<M)(i:Fin 3→Fin (M+1))(j:Fin 3):
    qvec (actualMissedPointQuat432 M hM i) j.succ=actualMissedPointCoord432 M (i j):=by
  unfold actualMissedPointQuat432
  simp only [qvec,unitQuat_fund]
  fin_cases j <;> simp [quat]

theorem actualQvecCoordLeNorm432 (u v:SU2)(j:Fin 4):
    |qvec u j-qvec v j|≤‖qvec u-qvec v‖:=by
  have hn:‖qvec u-qvec v‖^2=∑k:Fin 4,(qvec u k-qvec v k)^2:=by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hsum:(qvec u j-qvec v j)^2≤∑k:Fin 4,(qvec u k-qvec v k)^2:=
    Finset.single_le_sum (fun k _=>sq_nonneg _) (Finset.mem_univ j)
  rw [←hn] at hsum
  have hsq:|qvec u j-qvec v j|^2=(qvec u j-qvec v j)^2:=sq_abs _
  nlinarith [abs_nonneg (qvec u j-qvec v j),norm_nonneg (qvec u-qvec v),hsq]

theorem actualMissedPointSeparated432 (M:ℕ)(hM:0<M)
    (i i':Fin 3→Fin(M+1))(hne:i≠i'):
    (1:ℝ)/(4*M)≤chord (actualMissedPointQuat432 M hM i*
      (actualMissedPointQuat432 M hM i')⁻¹):=by
  classical
  have hj:∃j,i j≠i' j:=by
    by_contra h
    push_neg at h
    exact hne (funext h)
  obtain ⟨j,hj⟩:=hj
  have hVal:(i j).val≠(i' j).val:=fun he=>hj (Fin.ext he)
  have hGap:1≤|(i j).val-(i' j).val:ℤ|:=by omega
  have hGapR:(1:ℝ)≤|((i j).val:ℝ)-((i' j).val:ℝ)|:=by exact_mod_cast hGap
  have hM':(0:ℝ)<M:=by exact_mod_cast hM
  have hCoord: (1:ℝ)/(4*M)≤
      |actualMissedPointCoord432 M (i j)-actualMissedPointCoord432 M (i' j)|:=by
    unfold actualMissedPointCoord432
    have he:(((i j).val:ℝ)/(M:ℝ)-1/2)/4-
      (((i' j).val:ℝ)/(M:ℝ)-1/2)/4=
      (((i j).val:ℝ)-((i' j).val:ℝ))/(4*M):=by field_simp <;> ring
    rw [he,abs_div,abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right hGapR (by positivity)
  have hh:=actualQvecCoordLeNorm432 (actualMissedPointQuat432 M hM i)
    (actualMissedPointQuat432 M hM i') j.succ
  rw [actualMissedPointQuatLower432,actualMissedPointQuatLower432,relativeChordEuclidean] at hh
  exact hCoord.trans hh

/-- Finite original boundary cover receiver: each occupied actual
bin has a representative; if every quaternion candidate were within
epsilon of a mesh ratio, choose the corresponding bin. Two
candidates in one bin would violate literal separated patch.
No heat/audio/etc., only SU2 actual chord. -/
theorem actualBoundaryMissedPoint432 {B C:Type} [Fintype C]
    (mesh:Finset B)(ratio:B→SU2)(bin:B→C)(M:ℕ)(hM:0<M)
    (hCount:Fintype.card C<(M+1)^3)
    (hBin:∀x∈mesh,∀y∈mesh,bin x=bin y→
      chord (ratio x*(ratio y)⁻¹)≤(1:ℝ)/(64*M)):
    ∃p:SU2,∀x∈mesh,(1:ℝ)/(16*M)≤chord (p*(ratio x)⁻¹):=by
  classical
  by_contra! h
  let p:=actualMissedPointQuat432 M hM
  have hBad:∀i:Fin 3→Fin(M+1),∃x∈mesh,
      chord (p i*(ratio x)⁻¹)<(1:ℝ)/(16*M):=
    fun i=>h (p i)
  choose x hx hClose using hBad
  have hinj:Function.Injective (fun i=>bin (x i)):=by
    intro i j hij
    by_contra hne
    have hSep:=actualMissedPointSeparated432 M hM i j hne
    have hMid:=hBin (x i) (hx i) (x j) (hx j) hij
    have h3:chord (ratio (x j)*(p j)⁻¹)=chord (p j*(ratio (x j))⁻¹):=by
      rw [←chordInv (p j*(ratio (x j))⁻¹)]
      group
    have he:p i*(p j)⁻¹=
      (p i*(ratio (x i))⁻¹)*(ratio (x i)*(ratio (x j))⁻¹)*
      (ratio (x j)*(p j)⁻¹):=by group
    rw [he] at hSep
    have hmul:=nativeChordMul
      ((p i*(ratio (x i))⁻¹)*(ratio (x i)*(ratio (x j))⁻¹))
      (ratio (x j)*(p j)⁻¹)
    have hmul':=nativeChordMul (p i*(ratio (x i))⁻¹) (ratio (x i)*(ratio (x j))⁻¹)
    have hM':(0:ℝ)<M:=by exact_mod_cast hM
    rw [h3] at hmul
    have hFrac:(1:ℝ)/(4*M)=(4:ℝ)/(16*M):=by field_simp
    have hFrac':(1:ℝ)/(64*M)<1/(16*M):=by
      exact one_div_lt_one_div_of_lt (by positivity) (by positivity : (16:ℝ)*M<64*M)
    change (1:ℝ)/(4*M)≤chord _ at hSep
    rw [hFrac] at hSep
    linarith [hClose i,hClose j]
  have hcard:=Fintype.card_le_of_injective (fun i=>bin (x i)) hinj
  have hh:(M+1)^3≤Fintype.card C:=by simpa [Fintype.card_pi] using hcard
  omega

#print axioms actualMissedPointSeparated432
#print axioms actualBoundaryMissedPoint432
end
end XuGap.ActualRepairCompactAngle851
