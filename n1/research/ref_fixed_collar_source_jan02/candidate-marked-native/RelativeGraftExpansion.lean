import YM.CF.Sedge.Forward
import ReferenceFinePolynomial
set_option autoImplicit false
noncomputable section
namespace YM.CF.Fock.RelativeGraftExpansion
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [LinearOrder n]

/-- Ordered removals of distinct occupied slots act with a unit sign.
There is no reference to an overlap with any OTHER Gaussian. -/
lemma take_word (w : List n) (s : Finset n) (hn : w.Nodup) (hs : ∀ i∈w,i∈s) :
    ∃ c:ℂ, ‖c‖=1 ∧ acts (rollC takeF w) (basisKet s)=c • basisKet (s\w.toFinset) := by
  induction w with
  | nil=>exact ⟨1,by simp,by simp [rollC]⟩
  | cons i w ih=>
    have hh:=List.nodup_cons.mp hn
    obtain ⟨c,hc,he⟩:=ih hh.2 (fun j hj=>hs j (List.mem_cons_of_mem _ hj))
    have hi : i∈s\w.toFinset := mem_sdiff.mpr ⟨hs i List.mem_cons_self,by simpa using hh.1⟩
    refine ⟨c*parity i (s\w.toFinset),by simp [norm_mul,hc,parity],?_⟩
    rw [rollC,List.map_cons,List.prod_cons,act_mul,he,map_smul,take_act,if_pos hi,smul_smul]
    congr 2
    ext j
    simp [List.toFinset_cons,mem_sdiff,mem_erase,and_left_comm,and_assoc]

lemma put_word (w : List n) (s : Finset n) (hn : w.Nodup) (hs : ∀ i∈w,i∉s) :
    ∃ c:ℂ, ‖c‖=1 ∧ acts (rollC put w) (basisKet s)=c • basisKet (s∪w.toFinset) := by
  induction w with
  | nil=>exact ⟨1,by simp,by simp [rollC]⟩
  | cons i w ih=>
    have hh:=List.nodup_cons.mp hn
    obtain ⟨c,hc,he⟩:=ih hh.2 (fun j hj=>hs j (List.mem_cons_of_mem _ hj))
    have hi : i∉s∪w.toFinset := by simp [hs i List.mem_cons_self,hh.1]
    refine ⟨c*parity i (s∪w.toFinset),by simp [norm_mul,hc,parity],?_⟩
    rw [rollC,List.map_cons,List.prod_cons,act_mul,he,map_smul,put_act,if_neg hi,smul_smul]
    congr 2
    ext j
    simp [List.toFinset_cons,mem_union,or_left_comm,or_assoc]

/-- Exact occupancy-toggle operator, acting removals first, then
creations, with the existing ordered native product. -/
def toggle (s t : Finset n) : FC n :=
    rollC put ((t\s).sort (·≤·))*rollC takeF ((s\t).sort (·≤·))
lemma toggle_basis (s t : Finset n) :
    ∃ c:ℂ, ‖c‖=1 ∧ acts (toggle s t) (basisKet s)=c • basisKet t := by
  obtain ⟨a,ha,hA⟩:=take_word ((s\t).sort (·≤·)) s (Finset.sort_nodup _) (by simp +contextual)
  have he : s\((s\t).sort (·≤·)).toFinset=s∩t := by ext i; simp; tauto
  rw [he] at hA
  obtain ⟨b,hb,hB⟩:=put_word ((t\s).sort (·≤·)) (s∩t) (Finset.sort_nodup _) (by simp +contextual)
  have he' : (s∩t)∪((t\s).sort (·≤·)).toFinset=t := by ext i; simp;tauto
  rw [he'] at hB
  refine ⟨a*b,by simp [norm_mul,ha,hb],?_⟩
  rw [toggle,act_mul,hA,map_smul,hB,smul_smul]

def typedToggle (U : UNI n) (s t : Finset n) : FC n := twist (quantU U) (toggle s t)

/-- An arbitrary native Sea vector is exactly unit-phase times the
canonical occupied wedge; this is an overlap of the same reference
line, not a division by initial and graft vacuum overlap. -/
lemma sea_reference {P : Op n} {p : Wave n} (hp : Sea P p)
    (U : UNI n) (s : Finset n) (hP : P=twist U (cutM s)) :
    ∃ c : ℂ, ‖c‖=1 ∧ p=c • wedge U.val s := by
  have he := hp.1.symm
  rw [hP,act_twistLine] at he
  refine ⟨_,?_,he⟩
  have hn := hp.2
  rw [he,norm_smul,wedge_norm, mul_one] at hn
  exact hn

lemma typed_toggle_basis {P : Op n} {p : Wave n} (hp : Sea P p)
    (U : UNI n) (s t : Finset n) (hP : P=twist U (cutM s)) :
    ∃ c:ℂ, ‖c‖=1 ∧ acts (typedToggle U s t) p=c • wedge U.val t := by
  obtain ⟨a,ha,hA⟩:=sea_reference hp U s hP
  obtain ⟨b,hb,hB⟩:=toggle_basis s t
  refine ⟨a*b,by simp [norm_mul,ha,hb],?_⟩
  rw [hA,map_smul,typedToggle,twist_formula,←quant_column,←quant_column,act_mul,act_mul,act_unit,hB,map_smul,smul_smul]

/-- Exact complete excitation expansion of any input ket around the
actual chosen graft Sea. Coefficients are inner products in an
orthonormal basis; no division by the original-vs-graft vacuum overlap.
The only inverse phase here is of modulus one, already fixed by the
same reference and actual excitation word. -/
theorem excitation_expansion {P : Op n} {p : Wave n} (hP : IsStarProjection P)
    (hp : Sea P p) (ρ : Wave n) :
    ∃ (U : UNI n) (s : Finset n) (c : Finset n→ℂ), P=twist U (cutM s) ∧
      (∀ t,‖c t‖=1) ∧
      ρ=∑ t:Finset n,(c t)⁻¹ * inner ℂ (wedge U.val t) ρ • acts (typedToggle U s t) p := by
  obtain ⟨U,s,h⟩:=spot_projection P hP
  have hh (t:Finset n):∃ c:ℂ, ‖c‖=1 ∧ acts (typedToggle U s t) p=c • wedge U.val t :=
    typed_toggle_basis hp U s t h
  choose c hc hw using hh
  refine ⟨U,s,c,h,hc,?_⟩
  simp_rw [hw,smul_smul,(fun t=>show (c t)⁻¹*inner ℂ (wedge U.val t) ρ*c t =
      inner ℂ (wedge U.val t) ρ from by rw [mul_right_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hc];norm_num)),one_mul])]
  let V:=quantU U
  have he := basis_expand (acts (star V.val) ρ)
  have hh := congrArg (acts V.val) he
  rw [act_starUnit,map_sum] at hh
  simp only [map_smul,←quant_column] at hh
  have hi (t:Finset n): (acts (star V.val) ρ).ofLp t=inner ℂ (wedge U.val t) ρ := by
    rw [←basis_inner,act_inner,star_star,quant_column]
  simpa only [hi] using hh

/-- The linear combination of coordinate cry letters for a transformed
occupied (hole) U-column. No false assertion that ℓ1 is invariant. -/
lemma typed_take_cry (U : UNI n) (s : Finset n) (i : n) (hi : i∈s) :
    twist (quantU U) (takeF i) =
      ∑ j,star (U.val j i) • cry (twist U (cutM s)) (true,j) := by
  rw [←remove_take,twist_remove]
  let P:=twist U (cutM s)
  have hcol : acts P (acts U.val (basisKet i))=acts U.val (basisKet i) := by
    rw [P,twist_formula,act_mul,act_mul,act_unit,cut_basis,if_pos hi]
  nth_rw 1 [←hcol,←basis_expand (acts U.val (basisKet i))]
  simp only [map_sum,map_smul,basis_act]
  unfold remove
  rw [map_sum,star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,star_smul]
  change star (U.val j i) • remove (acts P (basisKet j)) = _
  rw [←prong_t]
  rfl

lemma typed_put_cry (U : UNI n) (s : Finset n) (i : n) (hi : i∉s) :
    twist (quantU U) (put i)=
      ∑ j,U.val j i • cry (twist U (cutM s)) (false,j) := by
  rw [←create_put,twist_create]
  let P:=twist U (cutM s)
  have hz : acts P (acts U.val (basisKet i))=0 := by
    rw [P,twist_formula,act_mul,act_mul,act_unit,cut_basis,if_neg hi,map_zero]
  have hcol : acts (1-P) (acts U.val (basisKet i))=acts U.val (basisKet i) := by rw [act_sub,act_one,hz,sub_zero]
  nth_rw 1 [←hcol,←basis_expand (acts U.val (basisKet i))]
  simp only [map_sum,map_smul,basis_act]
  simp [cry,seekF,prong_p]

end YM.CF.Fock.RelativeGraftExpansion
