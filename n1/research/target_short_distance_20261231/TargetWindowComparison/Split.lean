import TargetWindowComparison.Join

/-! Product volume in the reversed-first-half indexing of the reflected word. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ}

abbrev Config (m : ℕ) := Fin m → Space

def joinIndex (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (m+m) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv

def pasted (m : ℕ) : (Config m × Config m) ≃ᵐ Config (m+m) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => Space)).symm.trans
    (MeasurableEquiv.arrowCongr' (joinIndex m) (MeasurableEquiv.refl Space))

theorem pasted_preserves (m : ℕ) : MeasurePreserving (pasted m) volume volume :=
  (volume_preserving_arrowCongr' (joinIndex m) (MeasurableEquiv.refl Space)
    (MeasurePreserving.id _)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin m => Space))

theorem pasted_eq (x y : Config m) : pasted m (x,y) = join x y := by
  funext i
  let z := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Fin m ⊕ Fin m => Space)).symm (x,y)
  change z ((joinIndex m).symm i) = _
  refine Fin.addCases ?_ ?_ i
  · intro i
    rw [joinIndex,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_castAdd,join,Fin.append_left]
    rfl
  · intro i
    rw [joinIndex,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_natAdd,join,Fin.append_right]
    rfl

theorem density_join (p : ℕ) (z x y : Config m) :
    density p (join z z) (join x y) = density p z x * density p z y := by
  rw [density,Fin.prod_univ_add]
  simp only [join,Fin.append_left,Fin.append_right]
  congr 1
  exact Equiv.prod_comp Fin.revPerm (fun i => weight p (z i) (x i))

def tensor (K L : Config m → ℂ) (z : Config (m+m)) : ℂ := conj (K (head z)) * L (tail z)

theorem tensor_sample (p : ℕ) (z : Config m) (K L : Config m → ℂ) :
    sample p (join z z) (tensor K L) = conj (sample p z K) * sample p z L := by
  rw [sample,← (pasted_preserves m).integral_comp',sample,sample,← integral_conj,
    ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  rcases x with ⟨x,y⟩
  simp only [pasted_eq,tensor,head_join,tail_join,density_join,map_mul,
    Complex.conj_ofReal,Complex.ofReal_mul]
  ring

end
end TargetReconstruction.ShortTest
