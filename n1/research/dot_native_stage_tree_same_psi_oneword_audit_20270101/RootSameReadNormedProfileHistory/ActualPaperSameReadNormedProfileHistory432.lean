import ActualPaperSameReadNormedProfileColumn432
import ActualPaperSameReadNormalizedColumnHistory432

/-! Packet211 same-read normalized-column finite history on the actual
normed profile spaces when their continuous linear source/read maps and
operator prices are supplied. The two born arrays and physical prices
remain explicit; no substitution of Euclidean norm for the profile norm. -/
namespace Paper
open ContinuousLinearMap
open scoped BigOperators
noncomputable section

variable {E:ℕ→Type*}{H:Type*}[∀i,NormedAddCommGroup (E i)][∀i,NormedSpace ℂ (E i)]
  [NormedAddCommGroup H][NormedSpace ℂ H]

theorem actualPaperSameReadNormedProfileHistory432
    (P:∀i,E i→L[ℂ]H)(Bf Bc:∀i,H→L[ℂ]E i)(Af Ac:ℕ→(H→L[ℂ]H))
    (a b c p:ℕ→ℝ)(k:ℕ)(ha:∀i,0≤a i)(hb:∀i,0≤b i)(hc:∀i,0≤c i)(hp:∀i,0≤p i)
    (hfr:∀i<k,((P i).comp (Bf i)).comp (Af i)=ContinuousLinearMap.id ℂ H)
    (hcl:∀i<k,(Ac i).comp ((P i).comp (Bc i))=ContinuousLinearMap.id ℂ H)
    (hB:∀i<k,‖Bf i-Bc i‖≤a i*‖(Bf (i+1)).comp (Af (i+1))-(Bc (i+1)).comp (Ac (i+1))‖)
    (hAf:∀i<k,‖Af i‖≤b i)(hDc:∀i<k,‖(Bc i).comp (Ac i)‖≤c i)(hP:∀i<k,‖P i‖≤p i):
    ‖(Bf 0).comp (Af 0)-(Bc 0).comp (Ac 0)‖≤
      (∏i∈Finset.range k,(1+c i*p i)*a i*b i)*‖(Bf k).comp (Af k)-(Bc k).comp (Ac k)‖:=by
  apply actualPaperSameReadBackwardProduct432
    (fun i=>‖(Bf i).comp (Af i)-(Bc i).comp (Ac i)‖)
    (fun i=>(1+c i*p i)*a i*b i) k
  · intro i
    exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (hc i) (hp i))) (ha i)) (hb i)
  · intro i hi
    have hproj:1+‖(Bc i).comp (Ac i)‖*‖P i‖≤1+c i*p i:=
      add_le_add le_rfl (mul_le_mul (hDc i hi) (hP i hi) (norm_nonneg _) (hc i))
    calc
      _ ≤ (1+‖(Bc i).comp (Ac i)‖*‖P i‖)*‖Bf i-Bc i‖*‖Af i‖:=
        actualPaperSameReadNormedProfileBound432 (P i) (Bf i) (Bc i) (Af i) (Ac i) (hfr i hi) (hcl i hi)
      _ ≤ (1+c i*p i)*(a i*‖(Bf (i+1)).comp (Af (i+1))-(Bc (i+1)).comp (Ac (i+1))‖)*b i:=by
        apply mul_le_mul
        · exact mul_le_mul hproj (hB i hi) (norm_nonneg _) (add_nonneg zero_le_one (mul_nonneg (hc i) (hp i)))
        · exact hAf i hi
        · exact norm_nonneg _
        · exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg (hc i) (hp i))) (mul_nonneg (ha i) (norm_nonneg _))
      _ = (1+c i*p i)*a i*b i*‖(Bf (i+1)).comp (Af (i+1))-(Bc (i+1)).comp (Ac (i+1))‖:=by ring

end
end Paper
#print axioms Paper.actualPaperSameReadNormedProfileHistory432
