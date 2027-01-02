import ActualOldNativeSameWindowUniformResolventPrice432
import ActualOldNativeInstalledDetLocalLog432

/-! Dimension-free actual local determinant cap for ancillary owner
price. Same literal physical paired negative log and actual fixed
full selected A and empty same-tag Aflat. One C controls both full
absolute row/column sums of their difference; true common λ>0.
The local bound is 3C/(2λ), independent of r, period, or window size. -/
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.Sprint19
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col" => Link N.val×Fin 3

theorem actualOldNativeDetWindowUniformDiagPrice432 (L:ℕ)(r:ℝ)
    (A Aflat:Matrix Col Col ℝ)(lam C:ℝ)(hLam:0<lam)(hC:0≤C)
    (hA:(A-lam•(1:Matrix Col Col ℝ)).PosSemidef)
    (hF:(Aflat-lam•(1:Matrix Col Col ℝ)).PosSemidef)
    (hr:∀i,∑j,|(A-Aflat) i j|≤C)(hc:∀j,∑i,|(A-Aflat) i j|≤C)(q:Col):
    |∫u:ℝ in Ioi 0,actualOldNativeDetWindowResolventDiag432 L r Aflat u q-
      actualOldNativeDetWindowResolventDiag432 L r A u q|≤C/lam:=by
  classical
  let P:=actualOldNativeDetWindowPatch432 L r q
  let f:P↪Col:=⟨Subtype.val,Subtype.val_injective⟩
  let q0:P:=⟨q,actualOldNativeDetWindowCenter432 L r q⟩
  have hpA:=actualOldNativePrincipalFloor432 A f lam hA
  have hpF:=actualOldNativePrincipalFloor432 Aflat f lam hF
  have hpr:∀i:P,∑j:P,|(A.submatrix f f-Aflat.submatrix f f) i j|≤C:=by
    intro i
    change (∑j:P,|(A-Aflat) i.val j.val|)≤C
    calc
      _=∑j∈P,|(A-Aflat) i.val j|:=(Finset.sum_subtype _ (by simp) _).symm
      _≤∑j:Col,|(A-Aflat) i.val j|:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)
      _≤C:=hr i.val
  have hpc:∀j:P,∑i:P,|(A.submatrix f f-Aflat.submatrix f f) i j|≤C:=by
    intro j
    change (∑i:P,|(A-Aflat) i.val j.val|)≤C
    calc
      _=∑i∈P,|(A-Aflat) i j.val|:=(Finset.sum_subtype _ (by simp) _).symm
      _≤∑i:Col,|(A-Aflat) i j.val|:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)
      _≤C:=hc j.val
  have h:=actualOldNativeUniformResolventIntegralPrice432 (Aflat.submatrix f f) (A.submatrix f f)
    lam C hLam hC hpF hpA hpr hpc q0 q0
  have he:(fun u:ℝ=>actualOldNativeDetWindowResolventDiag432 L r Aflat u q-
      actualOldNativeDetWindowResolventDiag432 L r A u q)=
      (fun u:ℝ=>((Aflat.submatrix f f+u•(1:Matrix P P ℝ))⁻¹-
        (A.submatrix f f+u•(1:Matrix P P ℝ))⁻¹) q0 q0):=by
    funext u
    unfold actualOldNativeDetWindowResolventDiag432
    change (((Aflat+u•(1:Matrix Col Col ℝ)).submatrix f f)⁻¹) q0 q0-
        (((A+u•(1:Matrix Col Col ℝ)).submatrix f f)⁻¹) q0 q0=_
    have hh (D:Matrix Col Col ℝ):(D+u•(1:Matrix Col Col ℝ)).submatrix f f=
        D.submatrix f f+u•(1:Matrix P P ℝ):=by
      change D.submatrix f f+u•((1:Matrix Col Col ℝ).submatrix f f)=_
      rw [Matrix.submatrix_one f f.injective]
    rw [hh,hh]
    rfl
  rwa [he]

variable {Seed R:Type}[Fintype Seed][Fintype R]
theorem actualOldNativeInstalledDetUniformAncillaryPrice432
    (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:XuGap.Sprint19.Rows Col R)(Aflat:Matrix Col Col ℝ)(m C:ℝ)(hm:0<m)(hC:0≤C)
    (hA:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hF:(Aflat-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hr:∀i,∑j,|(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-Aflat) i j|≤C)
    (hc:∀j,∑i,|(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-Aflat) i j|≤C)
    (e:Link N.val):
    (actualOldNativeInstalledDetLocalExponent432 L sites r tree A Aflat e).re≤3*C/(2*m):=by
  let D:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
  have h:|actualOldNativeDetLocalPairNegativeLog432 L r D Aflat e|≤3*C/(2*m):=by
    unfold actualOldNativeDetLocalPairNegativeLog432
    calc
      _≤∑c:Fin 3,|(1/2:ℝ)*∫u:ℝ in Ioi 0,actualOldNativeDetWindowResolventDiag432 L r Aflat u (e,c)-
        actualOldNativeDetWindowResolventDiag432 L r D u (e,c)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑c:Fin 3,(1/2:ℝ)*(C/m):=Finset.sum_le_sum (fun c _=>by
        rw [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤1/2)]
        exact mul_le_mul_of_nonneg_left (actualOldNativeDetWindowUniformDiagPrice432 L r D Aflat m C hm hC hA hF hr hc (e,c)) (by norm_num))
      _=3*C/(2*m):=by simp;ring
  change -(actualOldNativeDetLocalPairNegativeLog432 L r D Aflat e)≤3*C/(2*m)
  exact (neg_le_abs _).trans h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowUniformDiagPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetUniformAncillaryPrice432
