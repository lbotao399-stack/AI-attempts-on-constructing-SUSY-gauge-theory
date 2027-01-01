import ActualFreeLocalFlux432
import ActualFreeChargeRows432

/-! Exact coefficient action of the two physical local fluxes on
the B1 chiral word, evaluated against the actual exterior free
covariance. The only remaining analytic supplier is the actual
one-letter radial flux residue into this coefficient array. -/
namespace ChargeCalibration
open LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

/-- At positive-chirality β, barq Xβ is literally zero. This
is the actual opposite-chiral coefficient, not a large-R vacuum
claim. -/
theorem barqX_plus_zero (β : Fin 2) (p : Fin 6) :
    qX (minusSpin 1) (plusSpin β) p=0 := by
  fin_cases β <;> simp [qX,plusSpin,minusSpin]

/-- Acting first q and then barq on the local positive spinor,
with its exterior fermion covariance. Old derivative μ acts on
the local coordinate (first argument), so the derivative is +. -/
def plusDoubleFluxColumn (x : R4) (β : Fin 2) (γ : Fin 4) : ℂ :=
  ∑ μ : Fin 4,∑ p : Fin 6,∑ a : Fin 4,
    qX (plusSpin 0) (plusSpin β) p*qF (minusSpin 1) p μ a*
      spinorFirst x μ a γ

theorem plusDoubleFluxColumn_eq (x : R4) (hx : x≠0) (β : Fin 2) (γ : Fin 4) :
    plusDoubleFluxColumn x β γ =
      16*∑ μ:Fin 4,oldT μ 0 1*spinorFirst x μ (plusSpin β) γ := by
  have hd : ∀ a,diracRows (fun μ b=>spinorFirst x μ b γ) a=0 := by
    intro a
    have h := congrArg (fun M : Dirac=>M a γ) (spinor_Dirac_row x hx)
    simpa [diracRows,Matrix.sum_apply,Matrix.mul_apply] using h
  have h := literal_free_anticommutator_spin 0 1 (plusSpin β)
    (fun μ b=>spinorFirst x μ b γ) hd
  simpa [spinAnti,barqX_plus_zero,plusDoubleFluxColumn] using h

/-- Ordered B12 Gaussian kernel from the literal two cross Wick
pairings. The local two fluxes differentiate each of its two
positive spinor letters, with product-derivation PLUS signs. -/
def oldB12kernel (x : R4) : ℂ :=
  3*(-spinorKernel 0 2 x*spinorKernel 1 3 x+
     spinorKernel 0 3 x*spinorKernel 1 2 x)

def oldB12DoubleFlux (x : R4) : ℂ :=
  3*(-plusDoubleFluxColumn x 0 2*spinorKernel 1 3 x-
      spinorKernel 0 2 x*plusDoubleFluxColumn x 1 3+
      plusDoubleFluxColumn x 0 3*spinorKernel 1 2 x+
      spinorKernel 0 3 x*plusDoubleFluxColumn x 1 2)

theorem oldB12_derivative (x : R4) (hx : x≠0) (μ : Fin 4) :
    partial μ oldB12kernel x=
      3*(-spinorFirst x μ 0 2*spinorKernel 1 3 x-
        spinorKernel 0 2 x*spinorFirst x μ 1 3+
        spinorFirst x μ 0 3*spinorKernel 1 2 x+
        spinorKernel 0 3 x*spinorFirst x μ 1 2) := by
  have h (a b : Fin 4) : DifferentiableAt ℝ (spinorKernel a b) x :=
    ((spinor_smooth a b).contDiffAt (nz_open.mem_nhds hx)).differentiableAt (by simp)
  unfold oldB12kernel partial
  simp_rw [fderiv_const_mul,fderiv_add,fderiv_neg,fderiv_mul,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply,smul_eq_mul]
  simp_rw [←partial,spinor_first x (normSq_pos x hx).ne']
  ring

/-- This is exactly the actual free nested SS receiver once
the radial local flux supplies its literal one-letter actions.
No replacement by an independently selected amplitude. -/
theorem oldB12_doubleFlux_derivative (x : R4) (hx : x≠0) :
    oldB12DoubleFlux x=16*∑ μ:Fin 4,oldT μ 0 1*partial μ oldB12kernel x := by
  unfold oldB12DoubleFlux
  simp_rw [plusDoubleFluxColumn_eq x hx,oldB12_derivative x hx]
  simp [plusSpin,Fin.sum_univ_four]
  ring

end
end ChargeCalibration

#print axioms ChargeCalibration.plusDoubleFluxColumn_eq
#print axioms ChargeCalibration.oldB12_doubleFlux_derivative

namespace ChargeCalibration
open LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open scoped BigOperators
noncomputable section

/-- Literal local raw q-actions for the two active B1 letters.
They keep the original increasing curvature plane and each
source color. They are not an action on the full Hilbert space. -/
def qXRaw (q β : Fin 4) (c : Fin 3) : Raw :=
  ∑ p : Fin 6, qX q β p • FreeAlgebra.ι ℂ (.curv [] (planeFirst p) (planeSecond p),c)

def qFRaw (q : Fin 4) (p : Fin 6) (c : Fin 3) : Raw :=
  ∑ μ : Fin 4,∑ a : Fin 4,qF q p μ a • FreeAlgebra.ι ℂ (.gluino [μ] a,c)

def doubleXRaw (β : Fin 2) (c : Fin 3) : Raw :=
  ∑ p : Fin 6,qX (plusSpin 0) (plusSpin β) p •
    qFRaw (minusSpin 1) p c

def qB1Raw : Raw :=
  ∑ c : Fin 3, qXRaw (plusSpin 0) 0 c*FreeAlgebra.ι ℂ (.gluino [] 1,c)-
    FreeAlgebra.ι ℂ (.gluino [] 0,c)*qXRaw (plusSpin 0) 1 c

def barqB1Raw : Raw :=
  ∑ c : Fin 3, qXRaw (minusSpin 1) 0 c*FreeAlgebra.ι ℂ (.gluino [] 1,c)-
    FreeAlgebra.ι ℂ (.gluino [] 0,c)*qXRaw (minusSpin 1) 1 c

theorem barqB1Raw_zero : barqB1Raw=0 := by
  have h (β : Fin 2) (c : Fin 3) : qXRaw (minusSpin 1) (plusSpin β) c=0 := by
    unfold qXRaw
    simp [barqX_plus_zero]
  unfold barqB1Raw
  change (∑ c:Fin 3,qXRaw (minusSpin 1) (plusSpin 0) c*FreeAlgebra.ι ℂ (.gluino [] 1,c)-
    FreeAlgebra.ι ℂ (.gluino [] 0,c)*qXRaw (minusSpin 1) (plusSpin 1) c)=0
  simp [h]

/-- barq(qB1) has the PLUS sum. qX is even and barq of each
untouched plus spinor vanishes, so the odd sign when barq crosses
the original first X cancels the original q derivation minus. -/
def doubleB1Raw : Raw :=
  ∑ c : Fin 3,doubleXRaw 0 c*FreeAlgebra.ι ℂ (.gluino [] 1,c)+
     FreeAlgebra.ι ℂ (.gluino [] 0,c)*doubleXRaw 1 c

theorem radial_expand_gluino_first (μ α : Fin 4) (c : Fin 3) :
    LinearJets.RadialRaw.expand (FreeAlgebra.ι ℂ (.gluino [μ] α,c))=
      FreeAlgebra.ι ℂ (.gluino [μ] α,c) := by
  fin_cases c <;>
    simp [LinearJets.RadialRaw.expand,LinearJets.RadialRaw.letter,
      LinearJets.RadialRaw.covs,LinearJets.RadialRaw.X,LinearJets.RadialRaw.D,
      LinearJets.RadialRaw.d,LinearJets.RadialRaw.cross,LinearJets.RadialRaw.potential,
      LinearJets.RadialRaw.jetsMul,LinearJets.RadialRaw.leibniz]

theorem radial_expand_doubleB1 : LinearJets.RadialRaw.expand doubleB1Raw=doubleB1Raw := by
  simp [doubleB1Raw,doubleXRaw,qFRaw,map_add,map_sum,map_mul,map_smul,
    radial_expand_gluino_zero,radial_expand_gluino_first]

end
end ChargeCalibration

#print axioms ChargeCalibration.barqB1Raw_zero
#print axioms ChargeCalibration.radial_expand_doubleB1

namespace ChargeCalibration
open LatticeGap GoT LatticeDag.FieldNodes LinearJets.RadialGaussian
open scoped BigOperators Matrix
noncomputable section

def derivativeGluinoTag (j : Fin 2) (μ a : Fin 4) (c : Fin 3) : Tagged 2 :=
  ⟨j,(.gluino [μ] a,c)⟩

theorem first_derivative_pair_recurrence (x : Fin 2→R4)
    (h : x 0≠x 1) (μ a b γ δ : Fin 4) (c d : Fin 3) :
    wickRec x 4 [derivativeGluinoTag 0 μ a c,oldGluinoTag 0 b c,
      oldGluinoTag 1 γ d,oldGluinoTag 1 δ d] =
      if c=d then -spinorFirst (x 0-x 1) μ a γ*spinorKernel b δ (x 0-x 1)+
        spinorFirst (x 0-x 1) μ a δ*spinorKernel b γ (x 0-x 1) else 0 := by
  classical
  have hx : normSq (x 0-x 1)≠0 := (normSq_pos _ (sub_ne_zero.mpr h)).ne'
  by_cases he : c=d <;>
    simp [wickRec,derivativeGluinoTag,oldGluinoTag,pairKernel,pairSign,isOdd,
      Fin.sum_univ_succ,he,partials,spinor_first _ hx] <;> ring

theorem second_derivative_pair_recurrence (x : Fin 2→R4)
    (h : x 0≠x 1) (μ a b γ δ : Fin 4) (c d : Fin 3) :
    wickRec x 4 [oldGluinoTag 0 a c,derivativeGluinoTag 0 μ b c,
      oldGluinoTag 1 γ d,oldGluinoTag 1 δ d] =
      if c=d then -spinorKernel a γ (x 0-x 1)*spinorFirst (x 0-x 1) μ b δ+
        spinorKernel a δ (x 0-x 1)*spinorFirst (x 0-x 1) μ b γ else 0 := by
  classical
  have hx : normSq (x 0-x 1)≠0 := (normSq_pos _ (sub_ne_zero.mpr h)).ne'
  by_cases he : c=d <;>
    simp [wickRec,derivativeGluinoTag,oldGluinoTag,pairKernel,pairSign,isOdd,
      Fin.sum_univ_succ,he,partials,spinor_first _ hx] <;> ring

def doubleFirstMonoid (μ a : Fin 4) (c : Fin 3) : FreeMonoid Factor :=
  FreeMonoid.ofList [(.gluino [μ] a,c),(.gluino [] 1,c)]
def doubleSecondMonoid (μ a : Fin 4) (c : Fin 3) : FreeMonoid Factor :=
  FreeMonoid.ofList [(.gluino [] 0,c),(.gluino [μ] a,c)]

def doubleFirstCoeff (p : Fin 6) (μ a : Fin 4) : ℂ :=
  qX (plusSpin 0) (plusSpin 0) p*qF (minusSpin 1) p μ a
def doubleSecondCoeff (p : Fin 6) (μ a : Fin 4) : ℂ :=
  qX (plusSpin 0) (plusSpin 1) p*qF (minusSpin 1) p μ a

theorem doubleB1_basis_sum :
    doubleB1Raw=
      ∑ c : Fin 3,∑ p : Fin 6,∑ μ : Fin 4,∑ a : Fin 4,
        (doubleFirstCoeff p μ a • LinearJets.RadialGaussian.basisRaw (doubleFirstMonoid μ a c)+
         doubleSecondCoeff p μ a • LinearJets.RadialGaussian.basisRaw (doubleSecondMonoid μ a c)) := by
  unfold doubleB1Raw doubleXRaw qFRaw doubleFirstCoeff doubleSecondCoeff
  simp only [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,smul_mul_assoc,mul_smul_comm,
    smul_smul,Finset.sum_add_distrib]
  simp [LinearJets.RadialGaussian.basisRaw,doubleFirstMonoid,doubleSecondMonoid,
    FreeMonoid.ofList_cons,MonoidAlgebra.of_mul,map_mul,
    FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- Exact finite raw double-contact Wick point, versus the actual
spectator B2. This is the word obtained from the radial local
one-letter flux, before integrating g and gp. -/
theorem actual_doubleB1_B2_point (x y : E4) (hxy : x≠y) :
    pointRaw (![x,y]) (![doubleB1Raw,rawB 2 3]) =
      oldB12DoubleFlux (oldCoords (x-y)) := by
  unfold pointRaw
  have h (i : Fin 2) : LinearJets.RadialRaw.expand (![doubleB1Raw,rawB 2 3] i)=
      ![doubleB1Raw,rawB 2 3] i := by
    fin_cases i
    · exact radial_expand_doubleB1
    · exact radial_expand_rawB _ _
  simp_rw [h]
  rw [rawMoment_eq_universal,doubleB1_basis_sum,rawB_basis_sum]
  -- expand the finite color, plane, derivative and spin sums in
  -- the two actual FreeAlgebra slots, then use the literal
  -- graded Wick recurrence on each monoid basis vector.
  simp_rw [bilinear_raw_sum,bilinear_raw_smul,rawMoment_basis]
  simp only [wickWord,doubleFirstMonoid,doubleSecondMonoid,pairMonoid,
    List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    FreeMonoid.toList_ofList,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
    List.append_assoc,List.cons_append,List.nil_append,List.length_cons,List.length_nil]
  have ho : oldCoords x≠oldCoords y := fun e=>hxy (oldCoords_injective e)
  simp_rw [first_derivative_pair_recurrence _ ho,second_derivative_pair_recurrence _ ho]
  simp only [←oldCoords_sub]
  unfold oldB12DoubleFlux plusDoubleFluxColumn doubleFirstCoeff doubleSecondCoeff
  simp_rw [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [Fin.sum_univ_three,Finset.sum_comm,Finset.sum_mul,Finset.mul_sum,
    mul_assoc,mul_comm,mul_left_comm]
  ring

end
end ChargeCalibration

#print axioms ChargeCalibration.actual_doubleB1_B2_point
