import ActualSlabDyadicNorm432
import TargetReconstruction.Reconstruction
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The original dyadic moment is the actual alternating
same-law word, not a hypothetical operator power. A finite sum
of actual admitted Past words is the word core. -/
namespace TargetReconstruction.Reconstruction.ActualSelected
open Paper Complex Filter
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- n alternating Astar/A entries in target decreasing time order.
shift is the actual one-slab earlier test translation. -/
def actualAlternatingSlab (shift : Word V → Word V)
    (a astar : V×Test) : ℕ → Word V → Word V
  | 0,w => w
  | n+1,w => astar :: shift (a :: shift (actualAlternatingSlab shift a astar n w))

theorem actualAlternatingAdmitted (shift : Word V → Word V)
    (a astar : V×Test) (ok : Word V → Prop)
    (ha : ∀ w,ok w→ok (a::shift w))
    (hs : ∀ w,ok w→ok (astar::shift w))
    (n : ℕ) (w : Word V) (hw : ok w) :
    ok (actualAlternatingSlab shift a astar n w) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact hs _ (ha _ ih)

/-- Powers of Astar*A agree exactly with the actual alternating
slab words. Actual shift is executed once per letter; no independent
moment or second heat factor is inserted here. -/
theorem actualSlabPowerWord (A Astar : H →ₗ[ℂ] H)
    (vec : Word V→H) (shift : Word V→Word V)
    (a astar : V×Test) (ok : Word V→Prop)
    (ha : ∀ w,ok w→ok (a::shift w))
    (hs : ∀ w,ok w→ok (astar::shift w))
    (hA : ∀ w,ok w→A (vec w)=vec (a::shift w))
    (hstar : ∀ w,ok w→Astar (vec w)=vec (astar::shift w))
    (n : ℕ) (w : Word V) (hw : ok w) :
    ((ActualSlab.slabB A Astar)^n) (vec w) =
      vec (actualAlternatingSlab shift a astar n w) := by
  induction n with
  | zero => simp [actualAlternatingSlab]
  | succ n ih =>
    rw [pow_succ',LinearMap.mul_apply,ih]
    have hk := actualAlternatingAdmitted shift a astar ok ha hs n w hw
    change Astar (A (vec (actualAlternatingSlab shift a astar n w))) = _
    rw [hA _ hk,hstar _ (ha _ hk)]
    rfl

/-- Same actual selected Gram carrier: finite linear combination
matrix coefficient of the alternating power is the finite sum of
literal reflection-word values, with original conjugate/linear
coefficients and no reordering of fermions. -/
theorem actualSlabMomentWordSum
    (G : Points V)
    (A Astar : H →ₗ[ℂ] H)
    (vec : Word V→H) (shift refl : Word V→Word V)
    (a astar : V×Test) (ok : Word V→Prop)
    (ha : ∀ w,ok w→ok (a::shift w))
    (hs : ∀ w,ok w→ok (astar::shift w))
    (hA : ∀ w,ok w→A (vec w)=vec (a::shift w))
    (hstar : ∀ w,ok w→Astar (vec w)=vec (astar::shift w))
    (hGram : ∀ u w,ok u→ok w→
      ⟪vec u,vec w⟫_ℂ=value G (refl u++w))
    (m n : ℕ) (c : Fin m→ℂ) (w : Fin m→Word V)
    (hw : ∀ i,ok (w i)) :
    ⟪∑ i,c i • vec (w i),
      ((ActualSlab.slabB A Astar)^n) (∑ j,c j • vec (w j))⟫_ℂ =
      ∑ i,∑ j,conj (c i)*c j*value G (refl (w i)++
        actualAlternatingSlab shift a astar n (w j)) := by
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  rw [actualSlabPowerWord A Astar vec shift a astar ok ha hs hA hstar n (w j) (hw j),
    hGram _ _ (hw i) (actualAlternatingAdmitted shift a astar ok ha hs n (w j) (hw j))]
  ring

/-- Actual fixed exterior word pairs give the dyadic moment
bound for every finite core vector. Pair constants may grow with
the chosen word, but the common field D (same ε and profile) is
independent of dyadic depth and all exterior words. -/
theorem actualSlabMomentFromWordPairs
    (G : Points V) (A Astar : H →ₗ[ℂ] H)
    (vec : Word V→H) (shift refl : Word V→Word V)
    (a astar : V×Test) (ok : Word V→Prop)
    (ha : ∀ w,ok w→ok (a::shift w))
    (hs : ∀ w,ok w→ok (astar::shift w))
    (hA : ∀ w,ok w→A (vec w)=vec (a::shift w))
    (hstar : ∀ w,ok w→Astar (vec w)=vec (astar::shift w))
    (hGram : ∀ u w,ok u→ok w→⟪vec u,vec w⟫_ℂ=value G (refl u++w))
    (D : ℝ) (hD : 0<D)
    (source : ∀ u w,ok u→ok w→∃ C : ℝ, ∀ᶠ i in atTop,
      ‖value G (refl u++actualAlternatingSlab shift a astar (2^i) w)‖ ≤
        C*(D^2)^(2^i:ℕ))
    (m : ℕ) (c : Fin m→ℂ) (w : Fin m→Word V) (hw : ∀ i,ok (w i)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      (⟪∑ i,c i•vec (w i),
        ((ActualSlab.slabB A Astar)^(2^n:ℕ)) (∑ j,c j•vec (w j))⟫_ℂ).re ≤
        C*(D^2)^(2^n:ℕ) := by
  choose C hC using fun i j : Fin m=>source (w i) (w j) (hw i) (hw j)
  refine ⟨∑ i,∑ j,‖c i‖*‖c j‖*C i j,?_⟩
  have he : ∀ᶠ n in atTop, ∀ i j : Fin m,
      ‖value G (refl (w i)++actualAlternatingSlab shift a astar (2^n) (w j))‖ ≤
        C i j*(D^2)^(2^n:ℕ) := by
    apply eventually_all.mpr
    intro i
    exact eventually_all.mpr (hC i)
  filter_upwards [he] with n hn
  rw [actualSlabMomentWordSum G A Astar vec shift refl a astar ok ha hs hA hstar
    hGram m (2^n) c w hw]
  calc
    _ ≤ ‖∑ i,∑ j,conj (c i)*c j*value G (refl (w i)++
        actualAlternatingSlab shift a astar (2^n) (w j))‖ := Complex.re_le_norm _
    _ ≤ ∑ i,∑ j,‖conj (c i)*c j*value G (refl (w i)++
        actualAlternatingSlab shift a astar (2^n) (w j))‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>norm_sum_le _ _)
    _ ≤ ∑ i,∑ j,(‖c i‖*‖c j‖*C i j)*(D^2)^(2^n:ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul,Complex.norm_conj]
      have h := mul_le_mul_of_nonneg_left (hn i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      convert h using 1 <;> ring
    _ = _ := by simp only [Finset.sum_mul]

/-- Original (18) on the algebraic actual selected reflection word
core. The many-slab source provides only scalar moment bounds;
boundedness of A is deduced. -/
theorem actualSlabNormFromSameLawWords
    (G : Points V) (A Astar : H →ₗ[ℂ] H)
    (vec : Word V→H) (shift refl : Word V→Word V)
    (a astar : V×Test) (ok : Word V→Prop)
    (ha : ∀ w,ok w→ok (a::shift w))
    (hs : ∀ w,ok w→ok (astar::shift w))
    (hA : ∀ w,ok w→A (vec w)=vec (a::shift w))
    (hstar : ∀ w,ok w→Astar (vec w)=vec (astar::shift w))
    (hGram : ∀ u w,ok u→ok w→⟪vec u,vec w⟫_ℂ=value G (refl u++w))
    (hadj : ∀ x y,⟪A x,y⟫_ℂ=⟪x,Astar y⟫_ℂ)
    (span : ∀ ψ : H,∃ (m : ℕ) (c : Fin m→ℂ) (w : Fin m→Word V),
      (∀ i,ok (w i)) ∧ ψ=∑ i,c i•vec (w i))
    (D : ℝ) (hD : 0<D)
    (source : ∀ u w,ok u→ok w→∃ C : ℝ, ∀ᶠ i in atTop,
      ‖value G (refl u++actualAlternatingSlab shift a astar (2^i) w)‖ ≤
        C*(D^2)^(2^i:ℕ)) :
    ∀ ψ,‖A ψ‖≤D*‖ψ‖ := by
  apply ActualSlab.actualSlabCoreNorm A Astar hadj D hD
  intro ψ _
  obtain ⟨m,c,w,hw,rfl⟩ := span ψ
  exact actualSlabMomentFromWordPairs G A Astar vec shift refl a astar ok
    ha hs hA hstar hGram D hD source m c w hw

end
end TargetReconstruction.Reconstruction.ActualSelected
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSlabPowerWord
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSlabMomentWordSum
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualSlabNormFromSameLawWords
