import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! Exact finite coarse torus character algebra and Parseval.
No smoothness, finite-volume, or large period callback. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
abbrev RawTopCoarseFourierSite432(M:ℕ):=Fin 4→ZMod M
variable {M:ℕ}[NeZero M]

def rawTopCoarsePhase432(k x:RawTopCoarseFourierSite432 M):Circle:=
  ZMod.toCircle (∑i,k i*x i)

theorem rawTopCoarsePhaseAdd432(k x z:RawTopCoarseFourierSite432 M):
    rawTopCoarsePhase432 k (x+z)=rawTopCoarsePhase432 k x*rawTopCoarsePhase432 k z:=by
  unfold rawTopCoarsePhase432
  simp [mul_add,Finset.sum_add_distrib,AddChar.map_add_eq_mul]

theorem rawTopCoarsePhaseAddFirst432(k t x:RawTopCoarseFourierSite432 M):
    rawTopCoarsePhase432 (k+t) x=rawTopCoarsePhase432 k x*rawTopCoarsePhase432 t x:=by
  unfold rawTopCoarsePhase432
  simp [add_mul,Finset.sum_add_distrib,AddChar.map_add_eq_mul]

theorem rawTopCoarsePhaseOne432(k:RawTopCoarseFourierSite432 M):rawTopCoarsePhase432 k 0=1:=by
  simp [rawTopCoarsePhase432]

theorem rawTopCoarsePhaseSum432(x:RawTopCoarseFourierSite432 M):
    (∑k:RawTopCoarseFourierSite432 M,(rawTopCoarsePhase432 k x:ℂ))=
      if x=0 then (Fintype.card (RawTopCoarseFourierSite432 M):ℂ) else 0:=by
  classical
  by_cases hx:x=0
  · subst x
    simp [rawTopCoarsePhaseOne432]
  · simp only [hx,if_false]
    have h:∃i,x i≠0:=by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i,hi⟩:=h
    let t:RawTopCoarseFourierSite432 M:=Pi.single i 1
    have ht:rawTopCoarsePhase432 t x≠1:=by
      unfold rawTopCoarsePhase432
      rw [←(ZMod.toCircle (N:=M)).map_zero_eq_one]
      apply ZMod.injective_toCircle.ne
      simpa [t,Pi.single_apply,Finset.sum_ite_eq',eq_comm] using hi
    let S:=∑k:RawTopCoarseFourierSite432 M,(rawTopCoarsePhase432 k x:ℂ)
    have he:S=S*(rawTopCoarsePhase432 t x:ℂ):=by
      calc
        S=∑k:RawTopCoarseFourierSite432 M,(rawTopCoarsePhase432 (k+t) x:ℂ):=by
          exact (Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _=>rfl)).symm
        _=_:=by
          simp_rw [rawTopCoarsePhaseAddFirst432,Circle.coe_mul,←Finset.sum_mul]
          rfl
    have ht':(rawTopCoarsePhase432 t x:ℂ)≠1:=fun h=>ht (Subtype.ext h)
    have hzero:S*(1-(rawTopCoarsePhase432 t x:ℂ))=0:=by linear_combination he
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr ht'.symm)

theorem rawTopCoarsePhaseConj432(k x:RawTopCoarseFourierSite432 M):
    star (rawTopCoarsePhase432 k x:ℂ)=(rawTopCoarsePhase432 k (-x):ℂ):=by
  have h:=rawTopCoarsePhaseAdd432 k x (-x)
  rw [add_neg_cancel,rawTopCoarsePhaseOne432] at h
  have he:(rawTopCoarsePhase432 k x)⁻¹=rawTopCoarsePhase432 k (-x):=inv_eq_of_mul_eq_one_right h.symm
  rw [←he,Circle.coe_inv_eq_conj]
  rfl

theorem rawTopCoarsePhaseOrthogonality432(x z:RawTopCoarseFourierSite432 M):
    ∑k:RawTopCoarseFourierSite432 M,star (rawTopCoarsePhase432 k x:ℂ)*
      (rawTopCoarsePhase432 k z:ℂ)=if x=z then (Fintype.card (RawTopCoarseFourierSite432 M):ℂ) else 0:=by
  classical
  simp_rw [rawTopCoarsePhaseConj432,←Circle.coe_mul,←rawTopCoarsePhaseAdd432]
  rw [rawTopCoarsePhaseSum432]
  simp [neg_add_eq_zero,eq_comm]

def rawTopCoarseDFT432(f:RawTopCoarseFourierSite432 M→ℂ)(k:RawTopCoarseFourierSite432 M):ℂ:=
  ∑x,star (rawTopCoarsePhase432 k x:ℂ)*f x

theorem rawTopCoarseDFTShift432(f:RawTopCoarseFourierSite432 M→ℂ)(t k:RawTopCoarseFourierSite432 M):
    rawTopCoarseDFT432 (fun x=>f (x+t)) k=(rawTopCoarsePhase432 k t:ℂ)*rawTopCoarseDFT432 f k:=by
  unfold rawTopCoarseDFT432
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun x=>?_ )
  change star (rawTopCoarsePhase432 k x:ℂ)*f (x+t)=
    (rawTopCoarsePhase432 k t:ℂ)*(star (rawTopCoarsePhase432 k (x+t):ℂ)*f (x+t))
  rw [rawTopCoarsePhaseAdd432,Circle.coe_mul,star_mul]
  have h:(rawTopCoarsePhase432 k t:ℂ)*star (rawTopCoarsePhase432 k t:ℂ)=1:=by
    rw [rawTopCoarsePhaseConj432,←Circle.coe_mul,←rawTopCoarsePhaseAdd432,add_neg_cancel,rawTopCoarsePhaseOne432]
    rfl
  linear_combination -f (x+t)*star (rawTopCoarsePhase432 k x:ℂ)*h
  
theorem rawTopCoarseDFTParsevalComplex432(f:RawTopCoarseFourierSite432 M→ℂ):
    ∑k,star (rawTopCoarseDFT432 f k)*rawTopCoarseDFT432 f k=
      (Fintype.card (RawTopCoarseFourierSite432 M):ℂ)*∑x,star (f x)*f x:=by
  classical
  unfold rawTopCoarseDFT432
  simp_rw [star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=∑x:RawTopCoarseFourierSite432 M,∑z:RawTopCoarseFourierSite432 M,
        star (f x)*f z*(∑k:RawTopCoarseFourierSite432 M,star (rawTopCoarsePhase432 k z:ℂ)*(rawTopCoarsePhase432 k x:ℂ)):=by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _=_:=by
      simp_rw [rawTopCoarsePhaseOrthogonality432]
      simp_rw [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem rawTopCoarsePhaseSymm432(k x:RawTopCoarseFourierSite432 M):
    rawTopCoarsePhase432 k x=rawTopCoarsePhase432 x k:=by
  unfold rawTopCoarsePhase432
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def rawTopCoarseIDFT432(f:RawTopCoarseFourierSite432 M→ℂ)(x:RawTopCoarseFourierSite432 M):ℂ:=
  (Fintype.card (RawTopCoarseFourierSite432 M):ℂ)⁻¹*∑k,(rawTopCoarsePhase432 k x:ℂ)*f k

theorem rawTopCoarseDFTIDFT432(f:RawTopCoarseFourierSite432 M→ℂ)(k:RawTopCoarseFourierSite432 M):
    rawTopCoarseDFT432 (rawTopCoarseIDFT432 f) k=f k:=by
  classical
  have hcard:(Fintype.card (RawTopCoarseFourierSite432 M):ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  unfold rawTopCoarseDFT432 rawTopCoarseIDFT432
  let C:ℂ:=(Fintype.card (RawTopCoarseFourierSite432 M):ℂ)
  have he:∀j:RawTopCoarseFourierSite432 M,
      ∑x:RawTopCoarseFourierSite432 M,star (rawTopCoarsePhase432 k x:ℂ)*(rawTopCoarsePhase432 j x:ℂ)=
          if k=j then C else 0:=by
    intro j
    simpa only [rawTopCoarsePhaseSymm432 k,rawTopCoarsePhaseSymm432 j] using rawTopCoarsePhaseOrthogonality432 k j
  calc
    _=∑x:RawTopCoarseFourierSite432 M,∑j:RawTopCoarseFourierSite432 M,
       C⁻¹*(star (rawTopCoarsePhase432 k x:ℂ)*(rawTopCoarsePhase432 j x:ℂ))*f j:=by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold C
      ring
    _=∑j:RawTopCoarseFourierSite432 M,C⁻¹*(∑x:RawTopCoarseFourierSite432 M,
       star (rawTopCoarsePhase432 k x:ℂ)*(rawTopCoarsePhase432 j x:ℂ))*f j:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum,Finset.sum_mul]
    _=_:=by
      simp_rw [he,mul_ite,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rw [inv_mul_cancel₀ hcard,one_mul]

theorem rawTopCoarseDFTAdd432(f g:RawTopCoarseFourierSite432 M→ℂ)(k:RawTopCoarseFourierSite432 M):
    rawTopCoarseDFT432 (fun y=>f y+g y) k=rawTopCoarseDFT432 f k+rawTopCoarseDFT432 g k:=by
  unfold rawTopCoarseDFT432
  simp [mul_add,Finset.sum_add_distrib]

theorem rawTopCoarseDFTSub432(f g:RawTopCoarseFourierSite432 M→ℂ)(k:RawTopCoarseFourierSite432 M):
    rawTopCoarseDFT432 (fun y=>f y-g y) k=rawTopCoarseDFT432 f k-rawTopCoarseDFT432 g k:=by
  unfold rawTopCoarseDFT432
  simp [mul_sub,Finset.sum_sub_distrib]

theorem rawTopCoarseDFTMul432(f:RawTopCoarseFourierSite432 M→ℂ)(a:ℂ)(k:RawTopCoarseFourierSite432 M):
    rawTopCoarseDFT432 (fun y=>a*f y) k=a*rawTopCoarseDFT432 f k:=by
  unfold rawTopCoarseDFT432
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem rawTopCoarseDFTSum432 {D:Type}[Fintype D](f:D→RawTopCoarseFourierSite432 M→ℂ)(k:RawTopCoarseFourierSite432 M):
    rawTopCoarseDFT432 (fun y=>∑d,f d y) k=∑d,rawTopCoarseDFT432 (f d) k:=by
  unfold rawTopCoarseDFT432
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopCoarseDFTParsevalComplex432
#print axioms Step17Source.Occupied.Marked.rawTopCoarseDFTShift432

#print axioms Step17Source.Occupied.Marked.rawTopCoarseDFTIDFT432
