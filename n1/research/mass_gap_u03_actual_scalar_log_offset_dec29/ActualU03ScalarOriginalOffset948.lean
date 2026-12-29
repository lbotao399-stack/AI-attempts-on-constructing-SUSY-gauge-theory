import XuGap.ActualU03ScalarBetaBand948
import XuGap.ActualU03FlatPrecisionLog948
import XuGap.ActualU03PairedGramLog948
import XuGap.ActualU03ScalarLinkCounts948

/-! Original reset (7) with the literal flat precision and the
literal actual compressed Gram (including the wave) on the same
volume. No separate per-site log determinant inputs. -/
noncomputable section
namespace XuGap.ActualU03ScalarOriginalOffset948
open Matrix
open XuGap.ActualU03ScalarResetPrice948
open XuGap.ActualU03ScalarBetaBand948
open XuGap.ActualU03FlatPrecisionLog948
open XuGap.ActualU03PairedGramLog948
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def offsetConstant (L d D j₀ lp up lg ug S:ℝ) :=
  4*(|Real.log d|+|Real.log D|+3/2)+
  (3*L^4+1)*((3/2)*(|Real.log (2*Real.pi)|+1)+|Real.log j₀|)+
  (3*(3*L^4+1)*(|Real.log lp|+|Real.log up|))/2+
  6*(|Real.log lg|+|Real.log ug|)+S

theorem original_offset_bound (A:Matrix I I ℝ) (hA:A.IsHermitian)
    (Z:Matrix J J ℂ) (hZ:Z.IsHermitian)
    (V L:ℕ) (hI:Fintype.card I=3*(3*L^4+1)*V) (hJ:Fintype.card J=12*V)
    (β y bond d D j₀ lam lp up lg ug shortSum S:ℝ)
    (hβ:1≤β) (hy:1≤y) (hband:β≤3*y/2) (hd:0<d) (hD:0<D) (hj:0<j₀)
    (halo:∀ i,lp≤hA.eigenvalues i) (hahi:∀ i,hA.eigenvalues i≤up)
    (hzlo:∀ j,lg≤hZ.eigenvalues j) (hzhi:∀ j,hZ.eigenvalues j≤ug)
    (hlp:0<lp) (hup:0<up) (hlg:0<lg) (hug:0<ug)
    (hlam:0<lam) (hdet:(lam:ℂ)*(lam:ℂ)=det Z)
    (hblo:d*β^(-(3:ℝ)/2)≤bond) (hbhi:bond≤D*β^(-(3:ℝ)/2))
    (hS:0≤S) (hs:|shortSum|≤S*V) :
    |resetOffset V L β bond j₀ (Real.log (det A)) (Real.log lam) shortSum|≤
    offsetConstant L d D j₀ lp up lg ug S*(1+Real.log y)*V := by
  have hb:=bond_price β bond d D y hβ hy hband hd hD hblo hbhi
  have hc:=chart_price β j₀ y hβ hy hband hj
  have hp:=actual_precision_log A hA lp up hlp hup halo hahi
  have hg:=actual_gram_log Z hZ lam lg ug hlam hlg hug hdet hzlo hzhi
  rw [hI,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hp
  norm_num at hp
  rw [hJ,Nat.cast_mul] at hg
  norm_num at hg
  let P:ℝ:=3*(3*(L:ℝ)^4+1)*(|Real.log lp|+|Real.log up|)
  let G:ℝ:=6*(|Real.log lg|+|Real.log ug|)
  have hp' : |Real.log (det A)|≤P*(V:ℝ) := by dsimp [P]; convert hp using 1; ring
  have hg' : |Real.log lam|≤G*(V:ℝ) := by dsimp [G]; convert hg using 1; ring
  have bound:=reset_offset_bound (V:ℝ) (L:ℝ) β bond j₀ (Real.log (det A)) (Real.log lam) shortSum
    _ _ P G S (by positivity) hb hc hp' hg' hs
  have hlog :0≤Real.log y:=Real.log_nonneg hy
  have hPg:0≤P/2+G+S := by dsimp [P,G]; positivity
  have hinc : 0≤(P/2+G+S)*Real.log y*V := by positivity
  calc
    _≤_:=bound
    _≤_:=by unfold offsetConstant; dsimp [P,G] at hinc ⊢; nlinarith only [hinc]

end XuGap.ActualU03ScalarOriginalOffset948
end

#print axioms XuGap.ActualU03ScalarOriginalOffset948.original_offset_bound
