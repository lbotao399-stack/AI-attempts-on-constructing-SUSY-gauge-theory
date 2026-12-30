import YM.SU5.FiniteGaugeData.Signal.Attestation
import YM.CF.Matter.Average
--@upstream 2 29
/-- The gauge transformation that is `t` at the site `l` and `1` elsewhere. -/
def lamp (t:G)(l:Site N):Plum.Troupe N:=fun u=> if u=node l then t else 1
/-- Its action on operators. -/
def turnAt (t:G)(l:Site N):FC (Single N)→ₗ[ℂ] FC (Single N) where
 toFun:=twist (quantU (tradew N (lamp t l)))
 map_add' x y:=map_add _ x y
 map_smul' a x:=twist_scalar _ x a
lemma turnAt_mul (t:G)(l:Site N)(x y:FC (Single N)): turnAt t l (x*y)=turnAt t l x*turnAt t l y:=map_mul (twist (quantU (tradew N (lamp t l)))) x y
lemma lamp_basis (t:G)(v:Single N): acts (tradew N (lamp t i)).val (basisKet v)=
    if v.1.1=i then ∑ s:SU.Slot,(matter t).val s v.2 • basisKet (v.1,s) else basisKet v:=by
 apply PiLp.ext; rintro ⟨b,j⟩; obtain ⟨a,k⟩:=v
 by_cases h:b=a
 · subst b; by_cases u:a.1=i
   · simp [tradew,jump_apply,- SU.matter_matrix,u,lamp,show node a.1=node i↔a.1=i from needle.eq_iff,basis_act,basis_apply,Finset.sum_apply,Pi.single_apply]
   · have w:node a.1≠node i:=fun e=>u (needle.eq_iff.mp e)
     simp [tradew,jump_apply,- SU.matter_matrix,u,lamp,w,basis_act,basis_apply,Matrix.one_apply]
 · by_cases u:a.1=i <;> simp [tradew,jump_apply,- SU.matter_matrix,h,u,basis_act,basis_apply,Ne.symm h,eq_comm]
/-- Operators that no transformation at the site `i` changes. -/
def Quiet : Submodule ℂ (FC (Single N)):= ⨅ t:G, LinearMap.eqLocus (turnAt t i) LinearMap.id
/-- Operators whose four transforms at the site `i` add to zero. -/
def Mute : Submodule ℂ (FC (Single N)):= LinearMap.ker (∑ k,turnAt (tetra k) i)
variable {i} in
lemma mem_quiet {x:FC (Single N)}: x∈Quiet i ↔ ∀ t,turnAt t i x=x:=by simp [Quiet,Submodule.mem_iInf]
variable {i} in
lemma mem_mute {x:FC (Single N)}: x∈Mute i ↔ ∑ k,turnAt (tetra k) i x=0:=by simp [Mute]
lemma quiet_mul: Quiet i*Quiet i ≤ (Quiet i:Submodule ℂ (FC (Single N))):=
 Submodule.mul_le.mpr fun x p y q=> mem_quiet.mpr fun t=>by rw [turnAt_mul,mem_quiet.mp p,mem_quiet.mp q]
lemma quiet_mute: Quiet i*Mute i ≤ (Mute i:Submodule ℂ (FC (Single N))):=
 Submodule.mul_le.mpr fun x p y q=> mem_mute.mpr (by simp_rw [turnAt_mul,mem_quiet.mp p]; rw [← Finset.mul_sum,mem_mute.mp q,mul_zero])
lemma mute_quiet: Mute i*Quiet i ≤ (Mute i:Submodule ℂ (FC (Single N))):=
 Submodule.mul_le.mpr fun x p y q=> mem_mute.mpr (by simp_rw [turnAt_mul,mem_quiet.mp q]; rw [← Finset.sum_mul,mem_mute.mp p,zero_mul])
/-- An operator in both spaces is zero. -/
lemma mute_zero {x:FC (Single N)}(p:x∈Mute i)(q:x∈Quiet i): x=0:=by
 have h:=mem_mute.mp p; simp_rw [mem_quiet.mp q] at h; rw [Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ] at h; exact (smul_eq_zero.mp h).resolve_left (by simp)
lemma keyArrival (S:Finset (Site N))(t:i∉S): arrivals (family k) S ≤ Quiet i:= by
 refine Submodule.span_le.mpr ?_; rintro _ ⟨v,e,rfl⟩; refine mem_quiet.mpr fun u=>?_
 change twist _ _=_; rw [←create_put,twist_create,lamp_basis,if_neg fun d:v.1.1=i=> t (d ▸ (mem_filter.mp e).2.1)]
lemma keyDepart (j:Site N): removals (family k) j ≤ if j=i then Mute i else Quiet i := by
 refine Submodule.span_le.mpr ?_; rintro _ ⟨v,e,rfl⟩
 have hv:v.1.1=j:=mem_singleton.mp (mem_filter.mp e).2.1
 split_ifs with h
 · refine mem_mute.mpr ?_
   have hs(u:G): turnAt u i (takeF v)=∑ s:SU.Slot,star ((matter u).val s v.2) • Fock.remove (basisKet (v.1,s)):=by
     change twist _ _=_; rw [←remove_take,twist_remove,lamp_basis,if_pos (hv.trans h)]
     unfold Fock.remove; simp_rw [map_sum,map_smul,star_sum,star_smul]
   simp_rw [hs]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
   exact Finset.sum_eq_zero fun s _=>by rw [← star_sum,tetra_entry,star_zero,zero_smul]
 · refine mem_quiet.mpr fun u=>?_
   change twist _ _=_; rw [←remove_take,twist_remove,lamp_basis,if_neg fun d=>h (hv.symm.trans d)]
lemma key_books (S:Finset (Site N))(t:i∉S)(j:Site N) : books (family k) S j ≤ if j=i then Mute i else Quiet i:=by
 refine (mul_le_mul' (keyDepart i k j) (keyArrival i k S t)).trans ?_
 split_ifs; exact mute_quiet i; exact quiet_mul i
/-- A word with one fermion removed at each site of `L` is mute at the sites of `L` and quiet elsewhere. -/
lemma keyGrace (S:Finset (Site N))(t:i∉S)(L: List (Site N))(h:L.Nodup): generous (family k) S L ≤ if i∈L then Mute i else Quiet i:=by
 induction L with
 | nil=> rw [if_neg List.not_mem_nil]; exact Submodule.one_le.mpr (mem_quiet.mpr fun u=>map_one (twist (quantU (tradew N (lamp u i)))))
 | cons j L ih=>
    obtain ⟨n,h⟩:=List.nodup_cons.mp h
    simp only [generous,List.map_cons,List.prod_cons]; refine (mul_le_mul' (key_books i k S t j) (ih h)).trans ?_
    by_cases u:j=i
    · subst u; rw [if_pos rfl,if_neg n,if_pos List.mem_cons_self]; exact mute_quiet _
    · rw [if_neg u]; by_cases m:i∈L
      · rw [if_pos m,if_pos (List.mem_cons_of_mem _ m)]; exact quiet_mute _
      · rw [if_neg m,if_neg (by simp [m,Ne.symm u])]; exact quiet_mul _
end Transit
end Ovation
end YM.CF.Signal
