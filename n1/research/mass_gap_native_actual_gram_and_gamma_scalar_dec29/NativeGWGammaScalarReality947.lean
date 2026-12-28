import XuGap.ActualNativeHalfOverlapComparator
namespace XuGap.NativeGWActualGammaReality947
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix InnerProductSpace
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator

theorem gammaSign_rev (i:Fin 4):gammaSign (Fin.rev i)=gammaSign i:=by
  fin_cases i
  · change gammaSign (3:Fin 4)=gammaSign (0:Fin 4)
    norm_num [gammaSign]
  · change gammaSign (2:Fin 4)=gammaSign (1:Fin 4)
    have h20:(2:Fin 4)≠0:=by decide
    have h23:(2:Fin 4)≠3:=by decide
    have h10:(1:Fin 4)≠0:=by decide
    have h13:(1:Fin 4)≠3:=by decide
    unfold gammaSign
    rw [if_neg (not_or.mpr ⟨h20,h23⟩),if_neg (not_or.mpr ⟨h10,h13⟩)]
  · change gammaSign (1:Fin 4)=gammaSign (2:Fin 4)
    have h20:(2:Fin 4)≠0:=by decide
    have h23:(2:Fin 4)≠3:=by decide
    have h10:(1:Fin 4)≠0:=by decide
    have h13:(1:Fin 4)≠3:=by decide
    unfold gammaSign
    rw [if_neg (not_or.mpr ⟨h10,h13⟩),if_neg (not_or.mpr ⟨h20,h23⟩)]
  · change gammaSign (0:Fin 4)=gammaSign (3:Fin 4)
    norm_num [gammaSign]

theorem gammaSign_star (i:Fin 4):star (gammaSign i)=gammaSign i:=by
  unfold gammaSign
  split <;> simp


end
end XuGap.NativeGWActualGammaReality947
#print axioms XuGap.NativeGWActualGammaReality947.gammaSign_rev
#print axioms XuGap.NativeGWActualGammaReality947.gammaSign_star
