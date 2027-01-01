import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
namespace XuGap.ActualU2QuaternionicBasis
noncomputable section
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (J:E→E)
variable (hJ2:∀ u,J (J u)= -u) (hJneg:∀u,J (-u)= -J u)
variable (hJinner:∀ u v, ⟪J u,J v⟫_ℂ=star ⟪u,v⟫_ℂ)
def pairOrthoRemainder (S:Submodule ℂ E) (u v:E):Submodule ℂ E where
  carrier:={x|x∈S ∧ ⟪u,x⟫_ℂ=0 ∧ ⟪v,x⟫_ℂ=0}
  zero_mem':=by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨S.add_mem hx.1 hy.1,by rw [inner_add_right,hx.2.1,hy.2.1,add_zero],by rw [inner_add_right,hx.2.2,hy.2.2,add_zero]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨S.smul_mem c hx.1,by rw [inner_smul_right,hx.2.1,mul_zero],by rw [inner_smul_right,hx.2.2,mul_zero]⟩
def pairFlat (L:List (E×E)):List E:=L.flatMap (fun p=>[p.1,p.2])
def GoodPairs (J:E→E) (S:Submodule ℂ E) (L:List (E×E)):Prop:=
  (∀ z∈L,z.1∈S ∧ z.2∈S ∧ z.2= -J z.1 ∧ ⟪z.1,z.1⟫_ℂ=1 ∧ ⟪z.2,z.2⟫_ℂ=1 ∧ ⟪z.1,z.2⟫_ℂ=0) ∧
  L.Pairwise (fun u v=>⟪u.1,v.1⟫_ℂ=0 ∧ ⟪u.1,v.2⟫_ℂ=0 ∧ ⟪u.2,v.1⟫_ℂ=0 ∧ ⟪u.2,v.2⟫_ℂ=0) ∧
  Submodule.span ℂ {u:E|u∈pairFlat L}=S

omit [FiniteDimensional ℂ E] in
include hJ2 hJinner in
theorem antiunitary_self_orthogonal (u:E): ⟪u,J u⟫_ℂ=0 := by
  have hh:=hJinner u (J u)
  rw [hJ2,inner_neg_right,←inner_conj_symm] at hh
  change -star (⟪u,J u⟫_ℂ)=star (⟪u,J u⟫_ℂ) at hh
  have hz:star (⟪u,J u⟫_ℂ)=0 := by linear_combination -hh/2
  exact star_eq_zero.mp hz

include hJ2 hJneg hJinner in
theorem quaternionic_basis_exists (S:Submodule ℂ E) (hS:∀u∈S,J u∈S):
    ∃ L:List (E×E),GoodPairs J S L := by
  classical
  generalize hm : Module.finrank ℂ S=m
  induction m using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases hbot:S=⊥
    · subst S
      refine ⟨[],?_⟩
      simp [GoodPairs,pairFlat]
    · obtain ⟨a,ha,hane⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let u:E:=((‖a‖:ℂ)⁻¹) • a
      let v:E:=-J u
      have hu:u∈S:=S.smul_mem _ ha
      have hv:v∈S:=S.neg_mem (hS u hu)
      have hnorm:‖u‖=1 := by
        dsimp [u]
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hane)]
      have huu:⟪u,u⟫_ℂ=1 := by rw [inner_self_eq_norm_sq_to_K,hnorm]; norm_num
      have hvv:⟪v,v⟫_ℂ=1 := by
        dsimp [v]
        rw [inner_neg_left,inner_neg_right,neg_neg,hJinner,huu,star_one]
      have huv:⟪u,v⟫_ℂ=0 := by dsimp [v]; rw [inner_neg_right,antiunitary_self_orthogonal J hJ2 hJinner,neg_zero]
      have hvu:⟪v,u⟫_ℂ=0 := inner_eq_zero_symm.mp huv
      have hJv:J v=u := by dsimp [v]; rw [hJneg,hJ2,neg_neg]
      let R:=pairOrthoRemainder S u v
      have hR:∀x∈R,J x∈R := by
        intro x hx
        rcases hx with ⟨hx,hux,hvx⟩
        refine ⟨hS x hx,?_,?_⟩
        · rw [←hJv,hJinner,hvx,star_zero]
        · dsimp [v]; rw [inner_neg_left,hJinner,hux,star_zero,neg_zero]
      have hRS:R<S := by
        apply lt_of_le_of_ne
        · exact fun x hx=>hx.1
        · intro he
          have hh : u∈R:=he ▸ hu
          have : ⟪u,u⟫_ℂ=0:=hh.2.1
          rw [huu] at this
          exact one_ne_zero this
      have hsm : Module.finrank ℂ R<m := by
        rw [←hm]
        exact Submodule.finrank_lt_finrank_of_lt hRS
      obtain ⟨L,hL⟩:=ih (Module.finrank ℂ R) hsm R hR rfl
      refine ⟨(u,v)::L,?_⟩
      rcases hL with ⟨hl,hcross,hspan⟩
      refine ⟨?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨hu,hv,rfl,huu,hvv,huv⟩
        · obtain ⟨ha,hb,hp,h1,h2,h3⟩:=hl z hz
          exact ⟨ha.1,hb.1,hp,h1,h2,h3⟩
      · rw [List.pairwise_cons]
        refine ⟨?_,hcross⟩
        intro z hz
        have ha: z.1∈R:=(hl z hz).1
        have hb: z.2∈R:=(hl z hz).2.1
        exact ⟨ha.2.1,hb.2.1,ha.2.2,hb.2.2⟩
      · apply le_antisymm
        · apply Submodule.span_le.mpr
          intro x hx
          simp [pairFlat] at hx
          rcases hx with rfl|rfl|hx
          · exact hu
          · exact hv
          · have hx' : x∈{u:E|u∈pairFlat L}:=by simpa [pairFlat] using hx
            have hxR:x∈R:=hspan ▸ Submodule.subset_span hx'
            exact hxR.1
        · intro x hx
          let y:=x-⟪u,x⟫_ℂ • u-⟪v,x⟫_ℂ • v
          have hy:y∈R := by
            refine ⟨S.sub_mem (S.sub_mem hx (S.smul_mem _ hu)) (S.smul_mem _ hv),?_,?_⟩
            · change ⟪u,x-⟪u,x⟫_ℂ • u-⟪v,x⟫_ℂ • v⟫_ℂ=0
              rw [inner_sub_right,inner_sub_right,inner_smul_right u u,inner_smul_right u v,huu,huv,mul_one,mul_zero,sub_self,sub_zero]
            · change ⟪v,x-⟪u,x⟫_ℂ • u-⟪v,x⟫_ℂ • v⟫_ℂ=0
              rw [inner_sub_right,inner_sub_right,inner_smul_right v u,inner_smul_right v v,hvu,hvv,mul_zero,mul_one,sub_zero,sub_self]
          let B:=Submodule.span ℂ {a:E|a∈pairFlat ((u,v)::L)}
          have hBu:u∈B:=Submodule.subset_span (by simp [pairFlat])
          have hBv:v∈B:=Submodule.subset_span (by simp [pairFlat])
          have hBy:y∈B:=by
            have hb : Submodule.span ℂ {a:E|a∈pairFlat L}≤B :=
              Submodule.span_mono (fun z hz=>by simp [B,pairFlat] at *; exact Or.inr (Or.inr hz))
            exact hb (hspan.symm ▸ hy)
          have hdecomp:x=y+⟪u,x⟫_ℂ • u+⟪v,x⟫_ℂ • v := by dsimp [y]; abel
          rw [hdecomp]
          exact B.add_mem (B.add_mem hBy (B.smul_mem _ hBu)) (B.smul_mem _ hBv)
#print axioms antiunitary_self_orthogonal
#print axioms quaternionic_basis_exists
end
end XuGap.ActualU2QuaternionicBasis
