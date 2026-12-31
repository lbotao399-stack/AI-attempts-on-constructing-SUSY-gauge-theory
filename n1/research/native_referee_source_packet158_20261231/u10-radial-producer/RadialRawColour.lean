import RadialGeneratorRaise
import ActualAdjointCross

/-! Actual radial expansion commutes with the existing LatticeGap.turn.
The only finite matrix identity is the literal old SU2 adjColor epsilon
identity proved in ActualAdjointCross. No arbitrary invariant section. -/
noncomputable section
open scoped BigOperators Matrix
open LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
namespace LinearJets.RadialRaw

abbrev O (u : SU2) (a b : Fin 3) : ℂ := (adjColor u a b:ℂ)

def turnJets (u : SU2) (A : ColourJets) : ColourJets := fun a ds => turn u (A a ds)
def colourJets (u : SU2) (A : ColourJets) : ColourJets := fun a ds => ∑ b, O u a b • A b ds

def Equivariant (A : ColourJets) : Prop := ∀ u, turnJets u A = colourJets u A

theorem map_leibniz_raw (u : SU2) (ds : Dirs) (A B : Jets) :
    turn u (leibniz ds A B) = leibniz ds (fun t => turn u (A t)) (fun t => turn u (B t)) := by
  induction ds generalizing A B with
  | nil => exact map_mul _ _ _
  | cons μ ds ih => simp only [leibniz,map_add,ih]

theorem leibniz_addL (ds : Dirs) (A B C : Jets) :
    leibniz ds (A+B) C = leibniz ds A C + leibniz ds B C := by
  induction ds generalizing A B C with
  | nil => exact add_mul _ _ _
  | cons μ ds ih => simp only [leibniz,Pi.add_apply,←Pi.add_def,ih]; abel

theorem leibniz_addR (ds : Dirs) (A B C : Jets) :
    leibniz ds A (B+C) = leibniz ds A B + leibniz ds A C := by
  induction ds generalizing A B C with
  | nil => exact mul_add _ _ _
  | cons μ ds ih => simp only [leibniz,Pi.add_apply,←Pi.add_def,ih]; abel

theorem leibniz_smulL (ds : Dirs) (z : ℂ) (A B : Jets) :
    leibniz ds (z • A) B = z • leibniz ds A B := by
  induction ds generalizing A B with
  | nil => exact smul_mul_assoc _ _ _
  | cons μ ds ih => simp only [leibniz,Pi.smul_apply,←Pi.smul_def,ih,smul_add]

theorem leibniz_smulR (ds : Dirs) (z : ℂ) (A B : Jets) :
    leibniz ds A (z • B) = z • leibniz ds A B := by
  induction ds generalizing A B with
  | nil => exact mul_smul_comm _ _ _
  | cons μ ds ih => simp only [leibniz,Pi.smul_apply,←Pi.smul_def,ih,smul_add]

theorem jetsMul_sum (u : SU2) (b c : Fin 3) (A B : ColourJets) (ds : Dirs) :
    jetsMul (colourJets u A b) (colourJets u B c) ds =
      ∑ i : Fin 3, ∑ j : Fin 3, (O u b i*O u c j) • jetsMul (A i) (B j) ds := by
  change leibniz ds.reverse (colourJets u A b) (colourJets u B c) = _
  -- all sums finite3, use bilinearity only, no commuting Raw factors
  simp [colourJets,Fin.sum_univ_three,jetsMul,leibniz_addL,leibniz_addR,
    leibniz_smulL,leibniz_smulR,smul_smul]
  abel

def crossSum (A B : ColourJets) (a : Fin 3) (ds : Dirs) : Raw :=
  ∑ b : Fin 3, ∑ c : Fin 3, ((RadialColour.eps a b c : ℝ):ℂ) • jetsMul (A b) (B c) ds

theorem cross_eq_sum (A B : ColourJets) (a : Fin 3) (ds : Dirs) : cross A B a ds = crossSum A B a ds := by
  fin_cases a <;> simp [cross,crossSum,RadialColour.eps,Fin.sum_univ_three,sub_eq_add_neg]

theorem cross_colour (u : SU2) (A B : ColourJets) (a : Fin 3) (ds : Dirs) :
    cross (colourJets u A) (colourJets u B) a ds = colourJets u (cross A B) a ds := by
  simp only [cross_eq_sum,crossSum,jetsMul_sum,colourJets,Finset.smul_sum,smul_smul]
  -- reorder scalar finite sums b,c,i,j into i,j,b,c, keeping Raw jets fixed.
  -- equality of each coefficient uses literal adjColor_eps, complexified.
  have h (i j : Fin 3) :
      ∑ b : Fin 3,∑ c : Fin 3, ((RadialColour.eps a b c:ℝ):ℂ)*O u b i*O u c j =
        ∑ k : Fin 3, O u a k*((RadialColour.eps k i j:ℝ):ℂ) := by
    exact_mod_cast RadialColour.adjColor_eps u a i j
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
        (∑ b : Fin 3, ∑ c : Fin 3, ((RadialColour.eps a b c:ℝ):ℂ)*O u b i*O u c j) •
          jetsMul (A i) (B j) ds := by
      simp only [Fin.sum_univ_three,add_smul,mul_assoc]; abel
    _ = _ := by simp only [h,Fin.sum_univ_three,add_smul,mul_assoc]; abel

theorem turn_cross (u : SU2) (A B : ColourJets) :
    turnJets u (cross A B) = cross (turnJets u A) (turnJets u B) := by
  funext a ds
  fin_cases a <;> simp [turnJets,cross,jetsMul,map_leibniz_raw,map_sub]

theorem cross_eqv {A B : ColourJets} (hA : Equivariant A) (hB : Equivariant B) : Equivariant (cross A B) := by
  intro u
  rw [turn_cross,hA u,hB u]
  funext a ds
  exact cross_colour u A B a ds

theorem B_eqv (ρ σ : Fin 4) : Equivariant (B ρ σ) := by
  intro u; funext a ds; rfl

theorem X_eqv (α : Fin 4) : Equivariant (X α) := by
  intro u; funext a ds; rfl

theorem potential_eqv (μ : Fin 4) : Equivariant (potential μ) := by
  intro u; funext a ds
  simp [turnJets,colourJets,potential,B,turn,FreeAlgebra.lift_ι_apply,map_sum,map_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b hb
  apply Finset.sum_congr rfl; intro i hi
  rw [smul_comm]

theorem add_eqv {A B : ColourJets} (hA : Equivariant A) (hB : Equivariant B) : Equivariant (A+B) := by
  intro u; funext a ds
  simp only [turnJets,Pi.add_apply,map_add,colourJets,smul_add,Finset.sum_add_distrib]
  rw [← congrFun (congrFun (hA u) a) ds,←congrFun (congrFun (hB u) a) ds]

theorem d_eqv (μ : Fin 4) {A : ColourJets} (hA : Equivariant A) : Equivariant (d μ A) := by
  intro u; funext a ds
  exact congrFun (congrFun (hA u) a) (ds++[μ])

theorem F_eqv (ρ σ : Fin 4) : Equivariant (F ρ σ) := add_eqv (B_eqv ρ σ) (cross_eqv (potential_eqv ρ) (potential_eqv σ))
theorem D_eqv (μ : Fin 4) {A : ColourJets} (hA : Equivariant A) : Equivariant (D μ A) := add_eqv (d_eqv μ hA) (cross_eqv (potential_eqv μ) hA)
theorem covs_eqv (ds : Dirs) {A : ColourJets} (hA : Equivariant A) : Equivariant (covs ds A) := by
  induction ds with
  | nil => exact hA
  | cons μ ds ih => exact D_eqv μ ih

theorem turn_expand (u : SU2) : (turn u).comp expand = expand.comp (turn u) := by
  apply FreeAlgebra.hom_ext
  funext p
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · simpa [expand,letter,turn,turnJets,colourJets] using congrFun (congrFun (covs_eqv ds (F_eqv ρ σ) u) a) []
  · simpa [expand,letter,turn,turnJets,colourJets] using congrFun (congrFun (covs_eqv ds (X_eqv α) u) a) []

#print axioms LinearJets.RadialRaw.cross_colour
#print axioms LinearJets.RadialRaw.turn_expand
end LinearJets.RadialRaw
