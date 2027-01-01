import Step05ActualNativeBlochCell432

/-! Testing a lifted quasi-periodic row at the finite cell tests
every lifted occurrence. The integer shifts are retained, and
backward propagation uses the nonzero actual phase. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open scoped BigOperators

theorem rawTopBlochZeroShiftMultiple432(L:ℕ)(u:Fin 4→ℂ)(hu:∀i,u i≠0)
    (f:RawTopBlochCoord432→ℂ)
    (hper:∀x i,f (rawTopBlochShift432 x i L)=u i*f x)
    (x:RawTopBlochCoord432)(j:Fin 4)(hx:f x=0)(k:ℤ):
    f (rawTopBlochShift432 x j ((L:ℤ)*k))=0:=by
  induction k using Int.induction_on with
  | zero=>simpa using hx
  | succ k ih=>
    rw [mul_add,mul_one,←rawTopBlochShiftAdd432,hper,ih,mul_zero]
  | pred k ih=>
    have h:=hper (rawTopBlochShift432 x j ((L:ℤ)*(-(k:ℤ)-1))) j
    rw [rawTopBlochShiftAdd432,show (L:ℤ)*(-(k:ℤ)-1)+L=L*(-(k:ℤ)) by ring,ih] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hu j)

theorem rawTopBlochCellReconstruct432(L:ℕ)(hL:0<L)(x:RawTopBlochCoord432):
    let r:=rawTopBlochCellEmbed432 (rawTopBlochCellResidue432 L hL x)
    let s:=fun i:Fin 4=>(L:ℤ)*(x i/(L:ℤ))
    rawTopBlochShift432 (rawTopBlochShift432 (rawTopBlochShift432 (rawTopBlochShift432 r 0 (s 0)) 1 (s 1)) 2 (s 2)) 3 (s 3)=x:=by
  intro r s
  have hr (i:Fin 4):r i=x i%(L:ℤ):=by
    unfold r rawTopBlochCellEmbed432 rawTopBlochCellResidue432
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hL.ne'))
  funext i
  fin_cases i <;> simp [rawTopBlochShift432,hr,s,Int.emod_add_mul_ediv]

theorem rawTopBlochCellZero432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)
    (f:RawTopBlochCoord432→ℂ)(hper:∀x i,f (rawTopBlochShift432 x i L)=u i*f x)
    (hzero:∀r:RawTopBlochCell432 L,f (rawTopBlochCellEmbed432 r)=0):
    ∀x,f x=0:=by
  intro x
  let r:=rawTopBlochCellEmbed432 (rawTopBlochCellResidue432 L hL x)
  let s:=fun i:Fin 4=>(L:ℤ)*(x i/(L:ℤ))
  have h0:f r=0:=hzero _
  have h1:f (rawTopBlochShift432 r 0 (s 0))=0:=
    rawTopBlochZeroShiftMultiple432 L u hu f hper r 0 h0 _
  have h2:f (rawTopBlochShift432 (rawTopBlochShift432 r 0 (s 0)) 1 (s 1))=0:=
    rawTopBlochZeroShiftMultiple432 L u hu f hper _ 1 h1 _
  have h3:f (rawTopBlochShift432 (rawTopBlochShift432 (rawTopBlochShift432 r 0 (s 0)) 1 (s 1)) 2 (s 2))=0:=
    rawTopBlochZeroShiftMultiple432 L u hu f hper _ 2 h2 _
  have h4:f (rawTopBlochShift432 (rawTopBlochShift432 (rawTopBlochShift432 (rawTopBlochShift432 r 0 (s 0)) 1 (s 1)) 2 (s 2)) 3 (s 3))=0:=
    rawTopBlochZeroShiftMultiple432 L u hu f hper _ 3 h3 _
  rw [rawTopBlochCellReconstruct432 L hL x] at h4
  exact h4

theorem rawTopBlochCellCurlClosed432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)
    (a:RawTopBlochCochain432)(hper:rawTopBlochCharacter432 L u a)
    (hc:∀r:RawTopBlochCell432 L,∀i j:Fin 4,
      let x:=rawTopBlochCellEmbed432 r
      a x i+a (rawTopBlochShift432 x i 1) j-a (rawTopBlochShift432 x j 1) i-a x j=0):
    rawTopBlochClosed432 a:=by
  intro x i j
  let f:=fun x:RawTopBlochCoord432=>a x i+a (rawTopBlochShift432 x i 1) j-a (rawTopBlochShift432 x j 1) i-a x j
  have hf:∀x k,f (rawTopBlochShift432 x k L)=u k*f x:=by
    intro x k
    unfold f
    rw [rawTopBlochShiftComm432 x k i,rawTopBlochShiftComm432 x k j,hper,hper,hper,hper]
    ring
  exact rawTopBlochCellZero432 L hL u hu f hf (fun r=>hc r i j) x

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochCellZero432
#print axioms Step17Source.Occupied.Marked.rawTopBlochCellCurlClosed432
