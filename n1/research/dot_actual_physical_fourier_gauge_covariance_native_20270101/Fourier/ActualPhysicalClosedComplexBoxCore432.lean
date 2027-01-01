import ActualHistoryCompactBoxCore432

/-! Obtain the fixed actual contour entry bound by compactness
inside the actual admitted larger physical box. No uniform
history estimate or root interval substitution. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Interval

def actualHistoryClosedComplexBox432 (v:ℝ):Set HistMomentum:=
  {p|∀i,|(p i).re|≤Real.pi+v ∧ |(p i).im|≤v}

theorem actualHistoryClosedComplexBoxCompact432 (v:ℝ):
    IsCompact (actualHistoryClosedComplexBox432 v):=by
  let K:=Set.Icc (fun _:Fin 4=>-Real.pi-v) (fun _=>Real.pi+v) ×ˢ
    Set.Icc (fun _:Fin 4=>-v) (fun _=>v)
  let f:(Fin 4→ℝ)×(Fin 4→ℝ)→HistMomentum:=fun q i=>(q.1 i:ℂ)+Complex.I*(q.2 i:ℂ)
  have hf:Continuous f:=by
    apply continuous_pi
    intro i
    fun_prop
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have he:f '' K=actualHistoryClosedComplexBox432 v:=by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩ i
      exact ⟨by simpa [f,Complex.mul_re,Complex.I_re,Complex.I_im] using
        (abs_le.mpr ⟨by linarith [hq.1.1 i],hq.1.2 i⟩),
        by simpa [f,Complex.mul_im,Complex.I_re,Complex.I_im] using
        (abs_le.mpr ⟨hq.2.1 i,hq.2.2 i⟩)⟩
    · intro hp
      refine ⟨(fun i=>(p i).re,fun i=>(p i).im),?_,?_⟩
      · exact ⟨⟨fun i=>by linarith [(abs_le.mp (hp i).1).1],fun i=>(abs_le.mp (hp i).1).2⟩,
          ⟨fun i=>(abs_le.mp (hp i).2).1,fun i=>(abs_le.mp (hp i).2).2⟩⟩
      · funext i
        apply Complex.ext <;> simp [f,Complex.mul_re,Complex.mul_im]
  rw [←he]
  exact hK.image hf


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryClosedComplexBoxCompact432
