import TotalJets.Lowering
import TotalJets.Charge

/-! # Projection on the pure-curvature labels -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag
open LatticeGap.Smooth
variable {ds : List (Fin 4)} {a : Fin 3} {α : Fin 4} {m k : ℕ}
variable {Φ : Smooth} {x y : R4} {w v : R4 → Fin 3 → ℂ}

/-! Gluino degree and the projection which discards every gluino factor. -/

def species (l : List Factor) : ℕ := (l.map count).sum

theorem species_cons (p : Factor) (l : List Factor) :
    species (p::l) = count p + species l := by simp [species]

theorem species_price (l : List Factor) : 3 * species l ≤ wordWeight l := by
  induction l with
  | nil => simp [species,wordWeight]
  | cons p l ih =>
    have e : count p ≤ 1 := by unfold count; split <;> decide
    have f := factor_price p
    rw [species_cons,cons_price]
    omega

theorem number_word (l : List Factor) : number (word l) = (species l : ℂ) • word l := by
  induction l with
  | nil => simp [species,word_nil,number,extend_one]
  | cons p l ih =>
    rw [word_cons,species_cons,number_mul,number_letter,ih,
      smul_mul_assoc,mul_smul_comm,Nat.cast_add,add_smul]

def bosons : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ fun p => if count p = 0 then FreeAlgebra.ι ℂ p else 0

theorem bosons_letter (p : Factor) :
    bosons (FreeAlgebra.ι ℂ p) = if count p = 0 then FreeAlgebra.ι ℂ p else 0 :=
  FreeAlgebra.lift_ι_apply _ _

theorem bosons_word (l : List Factor) :
    bosons (word l) = if species l = 0 then word l else 0 := by
  induction l with
  | nil => simp [word_nil,species]
  | cons p l ih =>
    rw [word_cons,species_cons,map_mul,bosons_letter,ih]
    simp only [Nat.add_eq_zero_iff]
    by_cases x : count p = 0 <;> by_cases y : species l = 0 <;> simp [x,y]

theorem bosons_raw (h : P ∈ rawDim n) : bosons P ∈ rawDim n := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,hl,hw,rfl⟩ := h
    rw [bosons_word]
    split
    · exact Submodule.subset_span ⟨l,hl,hw,rfl⟩
    exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

/-! Projection to pure curvature respects microscopic symmetries and all total derivatives. -/

theorem bosons_turn (u : SU2) (P : Raw) :
    bosons (turn u P) = turn u (bosons P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes]
  | grade1 p =>
    rw [turn_ι,map_sum,bosons_letter]
    obtain ⟨_ | _, a⟩ := p
    · simp only [map_smul,bosons_letter,count_curv,if_true,turn_ι]
    simp only [map_smul,bosons_letter,count_gluino,one_ne_zero,if_false,smul_zero,
      Finset.sum_const_zero,map_zero]
  | mul P Q h h' => simp only [map_mul,h,h']
  | add P Q h h' => simp only [map_add,h,h']

theorem bosons_poly (h : P ∈ polyDim n) : bosons P ∈ polyDim n :=
  ⟨bosons_raw h.1, fun u => by rw [← bosons_turn,h.2]⟩

theorem bosons_total (μ : Fin 4) (P : Raw) :
    bosons (total μ P) = total μ (bosons P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes,total,extend_scalar,map_zero]
  | grade1 p =>
    rw [total_generator,bosons_letter,bosons_letter,count_prolong]
    split
    · rw [total_generator]
    rw [map_zero]
  | mul P Q h h' => simp only [map_mul,total_mul,h,h',map_add]
  | add P Q h h' => simp only [map_add,h,h']

theorem bosons_par (P : Raw) : bosons (par P) = par (bosons P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes]
  | grade1 p =>
    rw [par_ι,map_smul,bosons_letter]
    by_cases e : count p = 0
    · rw [if_pos e,par_ι]
    rw [if_neg e,smul_zero,map_zero]
  | mul P Q h h' => simp only [map_mul,h,h']
  | add P Q h h' => simp only [map_add,h,h']

theorem bosons_refl (μ : Fin 4) (P : Raw) : bosons (refl μ P) = refl μ (bosons P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [refl_scalar,AlgHom.commutes]
  | grade1 p =>
    rw [refl_ι,bosons_letter]
    obtain ⟨_ | _, a⟩ := p
    · simp only [reflFactor_curv,map_smul,bosons_letter,count_curv,if_true,refl_ι]
    simp only [reflFactor_gluino,map_smul,map_sum,bosons_letter,count_gluino,one_ne_zero,
      if_false,smul_zero,Finset.sum_const_zero,map_zero]
  | mul P Q h h' => simp only [refl_mul,map_mul,h,h']
  | add P Q h h' => simp only [map_add,h,h']

section
variable {V W : Label}

/-! The auxiliary smooth specialization with every gluino zero. The interacting lattice measure is unchanged. -/

def sans (Φ : Smooth) : Smooth where
  A := Φ.A
  A_smooth := Φ.A_smooth
  size := Φ.size
  ψ k α x := (0:ℂ) • Φ.ψ k α x
  ψ_smooth k α := (Φ.ψ_smooth k α).const_smul _

theorem sans_value (Φ : Smooth) (P : Raw) : Φ.value (bosons P) = (sans Φ).value P := by
  induction P using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | grade1 p =>
    rw [bosons_letter]
    refine Eq.trans ?_ (FreeAlgebra.lift_ι_apply _ _).symm
    obtain ⟨_ | _, a⟩ := p
    · rw [count_curv,if_pos rfl]
      exact FreeAlgebra.lift_ι_apply _ _
    rename_i ds α
    rw [count_gluino, if_neg one_ne_zero,map_zero]
    change (0 : Grassmann Φ.size) = ExteriorAlgebra.ι ℂ
      (fun k => Φ.covs ds (fun x => (0:ℂ) • Φ.ψ k α x) 0 a)
    symm
    refine Eq.trans ?_ (map_zero (ExteriorAlgebra.ι ℂ (M := Fin Φ.size → ℂ)))
    congr 1
    funext k
    rw [covs_smul Φ 0 (Φ.ψ_smooth k α)]
    simp
  | mul P Q d d' => rw [map_mul,map_mul,d,d',map_mul]
  | add P Q d d' => rw [map_add,map_add,d,d',map_add]

theorem bosons_zero (h : P ∈ classicalZero) : bosons P ∈ classicalZero :=
  mem_zero.mpr fun Φ => by rw [sans_value,mem_zero.mp h]

def pureQ : Module.End ℂ Classical :=
  classicalZero.mapQ classicalZero bosons.toLinearMap (fun _ h => bosons_zero h)

/-- Degree zero in the gluinos. -/
def Z : Module.End ℂ Label :=
  pureQ.restrict (fun z hz => by
    obtain ⟨n,P,hP,hV⟩ := label_rep ⟨z,hz⟩
    have e : z = classicalZero.mkQ P := congrArg Subtype.val hV
    rw [e]
    exact (labelAt _ (bosons_poly hP)).property)

theorem Z_rep (e : V.1 = classicalZero.mkQ P) :
    (Z V).1 = classicalZero.mkQ (bosons P) := by
  change pureQ V.1 = _
  rw [e]
  rfl

theorem Z_level (h : V ∈ Label.dim n) : Z V ∈ Label.dim n := by
  obtain ⟨P,hP,hV⟩ := h
  exact ⟨_,bosons_poly hP,(Z_rep (V := V) hV.symm).symm⟩

/-! The degree-zero projection commutes with every derivative, parity and reflection. -/

theorem bosons_idem (P : Raw) : bosons (bosons P) = bosons P := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes]
  | grade1 p =>
    rw [bosons_letter]
    by_cases e : count p = 0 <;> simp [e,bosons_letter]
  | mul P Q h h' => simp only [map_mul,h,h']
  | add P Q h h' => simp only [map_add,h,h']

theorem bosons_number (P : Raw) : bosons (number P) = 0 := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [number,extend_scalar,map_zero]
  | grade1 p =>
    rw [number_letter,map_smul,bosons_letter]
    by_cases e : count p = 0 <;> simp [e]
  | mul P Q h h' => simp only [number_mul,map_add,map_mul,h,h',zero_mul,mul_zero,add_zero]
  | add P Q h h' => simp only [map_add,h,h',add_zero]

theorem Z_idem (V : Label) : Z (Z V) = Z V := by
  obtain ⟨P,e⟩ := exists_raw V
  apply Subtype.ext
  rw [Z_rep (Z_rep e),Z_rep e,bosons_idem]

theorem Z_charge (V : Label) : Z (charge V) = 0 := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  apply Subtype.ext
  rw [Z_rep (charge_rep h rfl),bosons_number,map_zero]
  rfl

theorem Z_D (μ : Fin 4) (V : Label) : Z (D μ V) = D μ (Z V) := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  apply Subtype.ext
  rw [Z_rep (D_rep _ h rfl),bosons_total,D_rep μ (bosons_poly h) (Z_rep rfl)]

theorem Z_par (V : Label) : Z (lpar V) = lpar (Z V) := by
  obtain ⟨P,e⟩ := exists_raw V
  apply Subtype.ext
  rw [Z_rep (lpar_mk _ _ e),bosons_par,lpar_mk _ _ (Z_rep e)]

theorem Z_refl (a : Fin 4) (V : Label) : Z (lrefl a V) = lrefl a (Z V) := by
  obtain ⟨P,e⟩ := exists_raw V
  apply Subtype.ext
  rw [Z_rep (lrefl_mk a _ _ e),bosons_refl,lrefl_mk _ _ _ (Z_rep e)]

end

#print axioms TotalJets.species
#print axioms TotalJets.species_cons
#print axioms TotalJets.species_price
#print axioms TotalJets.number_word
#print axioms TotalJets.bosons
#print axioms TotalJets.bosons_letter
#print axioms TotalJets.bosons_word
#print axioms TotalJets.bosons_raw
#print axioms TotalJets.bosons_turn
#print axioms TotalJets.bosons_poly
#print axioms TotalJets.bosons_total
#print axioms TotalJets.bosons_par
#print axioms TotalJets.bosons_refl
#print axioms TotalJets.sans
#print axioms TotalJets.sans_value
#print axioms TotalJets.bosons_zero
#print axioms TotalJets.pureQ
#print axioms TotalJets.Z
#print axioms TotalJets.Z_rep
#print axioms TotalJets.Z_level
#print axioms TotalJets.bosons_idem
#print axioms TotalJets.bosons_number
#print axioms TotalJets.Z_idem
#print axioms TotalJets.Z_charge
#print axioms TotalJets.Z_D
#print axioms TotalJets.Z_par
#print axioms TotalJets.Z_refl

end TotalJets
end
