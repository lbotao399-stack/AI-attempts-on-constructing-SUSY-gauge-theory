import ActualHistoryC3UniformPositive432
import ActualHistoryHermitianSpectralBounds432
import ActualPositiveContourSpectralRoot432

/-! Actual real C3 spectral interval from the literal PSD lower
and entry upper. This is the interval for the original prescribed
positive contour root; it is not an independently fitted sqrt. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder MatrixOrder

theorem actualHistC3GammaEntryCap432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(p:HistMomentum)
    (hp:∀i,(p i).im=0)(γ C Q:ℝ)(hγ:0≤γ)(hC:0≤C)(hQ:0≤Q)
    (hB:∀i j,‖actualC3FromDefect F 0 p i j‖≤C)
    (hD:∀a i,‖histDnext 3 p a i‖≤Q)(i j:HistThree):
    ‖actualC3FromDefect F γ p i j‖≤C+γ*(Fintype.card (HistFace 4):ℝ)*Q^2:=by
  let E:=histDnext 3 p
  have hG:‖(Eᴴ*E) i j‖≤(Fintype.card (HistFace 4):ℝ)*Q^2:=by
    rw [Matrix.mul_apply]
    calc
      _≤∑a:HistFace 4,‖Eᴴ i a*E a j‖:=norm_sum_le _ _
      _≤∑a:HistFace 4,Q^2:=by
        apply Finset.sum_le_sum
        intro a _
        simp only [Matrix.conjTranspose_apply,norm_mul,norm_star,pow_two]
        exact mul_le_mul (hD a i) (hD a j) (norm_nonneg _) hQ
      _=_:=by simp [nsmul_eq_mul]
  have he:actualC3FromDefect F γ p=actualC3FromDefect F 0 p+(γ:ℂ) • (Eᴴ*E):=by
    unfold actualC3FromDefect
    rw [actualHistDnextRealStar432 3 p hp]
    simp [E]
  rw [he,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _≤‖actualC3FromDefect F 0 p i j‖+‖(γ:ℂ)*(Eᴴ*E) i j‖:=norm_add_le _ _
    _≤C+γ*((Fintype.card (HistFace 4):ℝ)*Q^2):=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hγ]
      exact add_le_add (hB i j) (mul_le_mul_of_nonneg_left hG hγ)
    _=_:=by ring

theorem actualHistC3SpectralRootInterval432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(p:HistMomentum)(hp:∀i,(p i).im=0)
    (γ m C Q:ℝ)(hm:0<m)(hγ:0≤γ)(hC:0≤C)(hQ:0≤Q)
    (hLower:(actualC3FromDefect F γ p-(m:ℂ) • (1:Matrix HistThree HistThree ℂ)).PosSemidef)
    (hB:∀i j,‖actualC3FromDefect F 0 p i j‖≤C)
    (hD:∀a i,‖histDnext 3 p a i‖≤Q):
    let B:=actualC3FromDefect F γ
    let M:ℝ:=m+1+(Fintype.card HistThree:ℝ)*(C+γ*(Fintype.card (HistFace 4):ℝ)*Q^2)
    let hH:=actualHistC3HermitianReal432 F γ p hp
    (∀i,m≤hH.eigenvalues i) ∧
    (∀i,hH.eigenvalues i≤M) ∧
    actualPositiveContourRoot m M B p=
      (hH.eigenvectorUnitary:Matrix HistThree HistThree ℂ)*
        Matrix.diagonal (fun i=>(Real.sqrt (hH.eigenvalues i):ℂ))*star (hH.eigenvectorUnitary:Matrix HistThree HistThree ℂ):=by
  let B:=actualC3FromDefect F γ
  let V:=C+γ*(Fintype.card (HistFace 4):ℝ)*Q^2
  let M:ℝ:=m+1+(Fintype.card HistThree:ℝ)*V
  let hH:=actualHistC3HermitianReal432 F γ p hp
  have hLow:∀i,m≤hH.eigenvalues i:=actualHistHermitianEigenLower432 (B p) hH m hLower
  have hPos:(B p).PosDef:=by
    have hMPos:((m:ℂ) • (1:Matrix HistThree HistThree ℂ)).PosDef:=
      Matrix.PosDef.one.smul (by exact_mod_cast hm)
    have hh:=hMPos.add_posSemidef hLower
    convert hh using 1
    abel
  have hV:0≤V:=by unfold V;positivity
  have hHigh:∀i,hH.eigenvalues i≤M:=by
    intro i
    have hb:=actualHistPositiveEigenUpperFromEntries432 (B p) hPos V hV
      (fun j=>actualHistC3GammaEntryCap432 F p hp γ C Q hγ hC hQ hB hD j j) i
    have hh:hPos.1=hH:=Subsingleton.elim _ _
    rw [hh] at hb
    exact hb.trans (by unfold M;linarith)
  exact ⟨hLow,hHigh,actualPositiveContourRootSpectral432 m M B p hm hH hLow hHigh⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3SpectralRootInterval432
