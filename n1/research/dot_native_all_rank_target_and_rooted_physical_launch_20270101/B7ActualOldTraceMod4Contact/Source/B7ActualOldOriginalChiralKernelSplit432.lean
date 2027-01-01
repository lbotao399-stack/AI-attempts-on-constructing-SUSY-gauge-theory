import B7ActualOldOriginalChiralKernelParity432

/-! Explicit spectral-free splitting of an actual chirality-stable kernel
into the two chirality kernels and elementary mod-four arithmetic. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_chir_mulVec_sq (v:Slot n→ℂ):
    (chir:Op n)*ᵥ((chir:Op n)*ᵥv)=v:=by rw [Matrix.mulVec_mulVec,actual_chir_sq,Matrix.one_mulVec]

theorem original_chiral_kernel_split (M:Op n)
    (hstable:∀v:Slot n→ℂ,M*ᵥv=0→M*ᵥ((chir:Op n)*ᵥv)=0):
    Module.finrank ℂ (LinearMap.ker M.mulVecLin)=
      Module.finrank ℂ (originalChiralKernel M 1)+Module.finrank ℂ (originalChiralKernel M (-1)):=by
  let Kp:=originalChiralKernel M 1
  let Km:=originalChiralKernel M (-1)
  let K:=LinearMap.ker M.mulVecLin
  let G:Module.End ℂ (Slot n→ℂ):=(chir:Op n).mulVecLin
  have hsup:Kp⊔Km=K:=by
    apply le_antisymm
    · exact sup_le inf_le_left inf_le_left
    · intro v hv
      have hMv:M*ᵥv=0:=hv
      have hMGv:M*ᵥG v=0:=hstable v hMv
      have hG2:G (G v)=v:=actual_chir_mulVec_sq v
      let vp:Slot n→ℂ:=(1/2:ℂ) • (v+G v)
      let vm:Slot n→ℂ:=(1/2:ℂ) • (v-G v)
      have hpp:vp∈Kp:=by
        change vp∈LinearMap.ker M.mulVecLin ∧ vp∈Module.End.eigenspace G 1
        rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff]
        constructor
        · change M*ᵥvp=0
          unfold vp
          rw [Matrix.mulVec_smul,Matrix.mulVec_add,hMv,hMGv,add_zero,smul_zero]
        · unfold vp
          rw [map_smul,map_add,hG2,one_smul,add_comm (G v)]
      have hmm:vm∈Km:=by
        change vm∈LinearMap.ker M.mulVecLin ∧ vm∈Module.End.eigenspace G (-1)
        rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff]
        constructor
        · change M*ᵥvm=0
          unfold vm
          rw [Matrix.mulVec_smul,Matrix.mulVec_sub,hMv,hMGv,sub_zero,smul_zero]
        · unfold vm
          rw [map_smul,map_sub,hG2]
          module
      have he:vp+vm=v:=by unfold vp vm;module
      exact Submodule.mem_sup.mpr ⟨vp,hpp,vm,hmm,he⟩
  have hinf:Disjoint Kp Km:=by
    rw [Submodule.disjoint_def]
    intro v hp hm
    have hp':v∈Module.End.eigenspace G 1:=hp.2
    have hm':v∈Module.End.eigenspace G (-1):=hm.2
    rw [Module.End.mem_eigenspace_iff,one_smul] at hp'
    rw [Module.End.mem_eigenspace_iff,neg_smul,one_smul] at hm'
    have he:v= -v:=hp'.symm.trans hm'
    have hz:(2:ℂ) • v=0:=by
      calc
        _=v+v:=two_smul ℂ v
        _=v+(-v):=congrArg (v+·) he
        _=0:=add_neg_cancel _
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hf:=Submodule.finrank_sup_add_finrank_inf_eq Kp Km
  rw [hsup,hinf.eq_bot,finrank_bot,add_zero] at hf
  exact hf

theorem actual_kernel_mod_four_of_chiral_index (p q k:ℕ)(hp:Even p)(hq:Even q)
    (hk:k=p+q)(hi:(4:ℤ) ∣ (p:ℤ)-(q:ℤ)):4∣k:=by
  obtain ⟨a,ha⟩:=hp
  obtain ⟨b,hb⟩:=hq
  obtain ⟨c,hc⟩:=hi
  omega

theorem actual_kernel_zero_or_four_of_chiral_index (p q k:ℕ)(hp:Even p)(hq:Even q)
    (hk:k=p+q)(hi:(4:ℤ) ∣ (p:ℤ)-(q:ℤ)):k=0 ∨ 4≤k:=by
  have hd:=actual_kernel_mod_four_of_chiral_index p q k hp hq hk hi
  omega
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.original_chiral_kernel_split
#print axioms B7ActualOldOriginalObsGauge.actual_kernel_zero_or_four_of_chiral_index
