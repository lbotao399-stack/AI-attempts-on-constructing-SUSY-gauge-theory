import WeightTurn.Entries

/-! The first potentially exceptional label is a genuine curvature square in the smooth quotient. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open XuGap.ActualFiniteSU2OverlapU01

def face : Raw := ∑ a : Fin 3, word [(.curv [] 0 1,a),(.curv [] 0 1,a)]

theorem in_eight : face ∈ polyDim 8 := by
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨_,by simp,?_,rfl⟩, fun u => ?_⟩
  · simp [wordWeight,Letter.weight]
  have p (b c : Fin 3) : ∑ a, (adjColor u a b : ℂ) * (adjColor u a c : ℂ) =
      if b = c then 1 else 0 := by
    have z := congrArg (fun x : ℝ => (x : ℂ)) (adj_orthogonal u b c)
    push_cast at z
    rw [z]
    split_ifs <;> simp
  simp only [face,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    map_sum,map_mul,turn,FreeAlgebra.lift_ι_apply,Finset.sum_mul_sum,smul_mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,p,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

def plaquette : Label :=
  ⟨classicalZero.mkQ face, labelsUpTo_le 8 (Submodule.mem_map_of_mem in_eight)⟩

theorem pure_eight : PureWeight 8 plaquette := by
  apply Subtype.ext
  rw [at_rep 8 (V:=plaquette) (P:=face) rfl]
  change classicalZero.mkQ (piece 8 face) = classicalZero.mkQ face
  simp [face,piece_word,wordWeight,Letter.weight]

theorem face_phase : lQuarter plaquette = plaquette := by
  apply Subtype.ext
  rw [lQuarter_mk plaquette face rfl]
  change classicalZero.mkQ (rawQuarter face) = classicalZero.mkQ face
  simp [face,rawQuarter_word,factorPhase,letterPhase]

theorem face_reflect (μ : Fin 4) : lrefl μ plaquette = plaquette := by
  apply Subtype.ext
  rw [lrefl_mk μ plaquette face rfl]
  change classicalZero.mkQ (Symmetry.refl μ face) = classicalZero.mkQ face
  simp only [face,map_sum,word_cons,word_nil,mul_one,refl_mul,refl_ι,reflFactor_curv,
    smul_mul_smul_comm,Symmetry.sign_sq,one_smul]

end WeightTurn

#print axioms WeightTurn.in_eight
#print axioms WeightTurn.pure_eight
#print axioms WeightTurn.face_phase
#print axioms WeightTurn.face_reflect
