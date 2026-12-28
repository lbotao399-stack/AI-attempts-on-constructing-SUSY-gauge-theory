import FineCoefficient

/-!
# The two actual centered chiral mass rows in ordered spin, site and color coordinates
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate Matrix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op SU2 Mat2 advance fundamental plaquette
  adjColor collar plaquetteWeight gammaSpin gradingSpin chir liftSpin polarity slack charge spinJ orderedMatrix orderedWord pfaffianOrdered slotCount)
open XuGap.ActualU1GaugeAdmissionU01 (plaquetteGroup plaquette_group_matrix collar_chord_lt)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL
  adjoint_unitaryR)
variable {n : ℕ} {β : ℝ} {A : Config n}
open XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
variable {P : Op n} {V : Ket (Slot n)} {m : ℕ}
variable {l b r : List (Fields n)} {u : Fields n}
variable [NeZero n] (e : Even n) (h : twistedGauge β A ≠ 0) (t : EmptyState V)
variable {f g : State n} {W Y : Ket (Slot n)}
omit [NeZero n] in
theorem plus_X (i : RootColor n) (s : Fin 4) (b : s = 0 ∨ s = 1) (v : State n) :
    fineX (atSpin i s) v = particleAt (atSpin i s ᵥ* Jslot n) v := by
  have p := spin_plus i s b
  rw [pos_transpose] at p
  rw [fineX,negChir,posJ,Matrix.vecMul_sub,Matrix.vecMul_one,←Matrix.vecMul_vecMul,
    p,sub_self,LinearMap.add_apply,holeAt]
  have q : conjugated (0 : Test (Slot n)) = 0 := by ext; simp [conjugated]
  rw [q,map_zero]
  have z : eraseField (0 : Fields n) v = 0 := by
    apply ext_inner_left ℂ
    intro a
    rw [←insert_adjoint,inner_zero_right]
    have u := insert_scale (0:ℂ) (0:Fields n) a
    rw [zero_smul,zero_smul] at u
    rw [u,inner_zero_left]
  rw [z,zero_add]

omit [NeZero n] in
theorem plus_X_pair (i : RootColor n) (v : State n) :
    fineX (atSpin i 0) (fineX (atSpin i 1) v) = plusPair i v := by
  have p : atSpin i 1 ᵥ* Jslot n = -atSpin i 0 := by
    rw [←spin0_J,Matrix.vecMul_vecMul,Jslot_sq,Matrix.vecMul_neg,Matrix.vecMul_one]
  rw [plus_X i 0 (Or.inl rfl),plus_X i 1 (Or.inr rfl),spin0_J,p,particleAt,particleAt,map_neg]
  change insertField (fieldUnit i 1) (insertField (-fieldUnit i 0) v) = _
  rw [←neg_one_smul ℂ (fieldUnit i 0),insert_scale,neg_one_smul,map_neg]
  exact (neg_eq_of_add_eq_zero_left (insert_car _ _ _))

def massRows (i j : RootColor n) : Fin 4 → Test (Slot n) :=
  ![atSpin i 0,atSpin i 1,atSpin j 0,atSpin j 1]

omit [NeZero n] in
theorem two_mass_word (i j : RootColor n) (v : State n) :
    fineWord fineX (List.ofFn (massRows i j)) v = singleMass i (singleMass j v) := by
  change fineX (atSpin i 0) (fineX (atSpin i 1) (fineX (atSpin j 0) (fineX (atSpin j 1) v))) = _
  rw [plus_X_pair,plus_X_pair,double_mass]

include e h in
theorem four_coefficient (i j : RootColor n) :
    ⟪plusKet n,singleMass i (singleMass j (fineKet A))⟫_ℂ =
      jointRead 0 (List.ofFn (massRows i j)) (magneticGaussian A) (gaussian (-charge)) := by
  rw [periodic_auxiliary e h,two_mass_word,show Complex.I^4 = 1 by norm_num,one_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.plus_X
#print axioms XuGap.MagneticGrid.plus_X_pair
#print axioms XuGap.MagneticGrid.two_mass_word
#print axioms XuGap.MagneticGrid.four_coefficient
