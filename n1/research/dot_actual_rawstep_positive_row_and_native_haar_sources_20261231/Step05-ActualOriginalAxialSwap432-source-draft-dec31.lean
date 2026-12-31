import Step05ActualOriginalPhysicalBoundaryMesh432
import OriginalActualRepairPathCompatibility851

/-! Literal actual positive-path adjacent swap and appended axis
transport. Every intermediate vertex remains on same integer
retained rectangle via monotone count bound. Exact physical
plaquette, no Abelian or independent link approximation. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualFiniteSU2OverlapU01
  ActualNativeCurvatureChord851 ActualRepairPathCompatibility851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualAxialPathProduct432(V:ActualFiniteSU2OverlapU01.Config n):
    Index→List (Fin 4)→SU2
  | _, []=>1
  | x,i::s=>V (actualPhysicalMeshSite432 x,i)*actualAxialPathProduct432 V
      (x+actualAxisUnit432 i) s

def actualAxialPathEnd432:Index→List (Fin 4)→Index
  | x,[]=>x
  | x,i::s=>actualAxialPathEnd432 (x+actualAxisUnit432 i) s

theorem actualAxialEndCounts432(x:Index)(s:List (Fin 4))(j:Fin 4):
    actualAxialPathEnd432 x s j=x j+(s.count j:ℤ):=by
  induction s generalizing x with
  | nil=>simp [actualAxialPathEnd432]
  | cons i s ih=>
    rw [actualAxialPathEnd432,ih]
    by_cases he:j=i
    · subst j
      simp [actualAxisUnit432,Pi.add_apply,List.count_cons]
      omega
    · simp [actualAxisUnit432,Pi.add_apply,List.count_cons,he,Ne.symm he]

theorem actualAxialAppend432(V:ActualFiniteSU2OverlapU01.Config n)(x:Index)
    (s t:List (Fin 4)):
    actualAxialPathProduct432 V x (s++t)=
      actualAxialPathProduct432 V x s*
        actualAxialPathProduct432 V (actualAxialPathEnd432 x s) t:=by
  induction s generalizing x with
  | nil=>simp [actualAxialPathProduct432,actualAxialPathEnd432]
  | cons i s ih=>
    simp only [List.cons_append,actualAxialPathProduct432,actualAxialPathEnd432,ih]
    group

theorem actualAxialPrefixChord432(V:ActualFiniteSU2OverlapU01.Config n)
    (x:Index)(prefix s t:List (Fin 4)):
    chord (actualAxialPathProduct432 V x (prefix++s)*
      (actualAxialPathProduct432 V x (prefix++t))⁻¹)=
    chord (actualAxialPathProduct432 V (actualAxialPathEnd432 x prefix) s*
      (actualAxialPathProduct432 V (actualAxialPathEnd432 x prefix) t)⁻¹):=by
  rw [actualAxialAppend432,actualAxialAppend432]
  have he:actualAxialPathProduct432 V x prefix*
      actualAxialPathProduct432 V (actualAxialPathEnd432 x prefix) s*
        (actualAxialPathProduct432 V x prefix*
          actualAxialPathProduct432 V (actualAxialPathEnd432 x prefix) t)⁻¹=
      actualAxialPathProduct432 V x prefix*
        (actualAxialPathProduct432 V (actualAxialPathEnd432 x prefix) s*
          (actualAxialPathProduct432 V (actualAxialPathEnd432 x prefix) t)⁻¹)*
        (actualAxialPathProduct432 V x prefix)⁻¹:=by group
  rw [he,chordConj]

/-- Adjacent positive axis swap with the same suffix. Relative
holonomy is precisely original plaquette; actual torus advance
is bound via unique lifted physical mesh. -/
theorem actualAxialSwapChord432(V:ActualFiniteSU2OverlapU01.Config n)
    (x:Index)(j i:Fin 4)(s:List (Fin 4)):
    chord (actualAxialPathProduct432 V x (j::i::s)*
      (actualAxialPathProduct432 V x (i::j::s))⁻¹)=
      chord (plaquetteGroup V (actualPhysicalMeshSite432 x) j i):=by
  have hEnd:x+actualAxisUnit432 j+actualAxisUnit432 i=
      x+actualAxisUnit432 i+actualAxisUnit432 j:=by abel
  simp only [actualAxialPathProduct432,hEnd]
  rw [actualPhysicalMeshAdvance432,actualPhysicalMeshAdvance432]
  unfold plaquetteGroup
  congr 1
  group

/-- Positive coordinate path bounded by its endpoint in the true
integer rectangle. Any order of the same positive steps stays
inside; this is the original actual monotone support. -/
def actualAxialPathIn432(P:Rect)(x:Index)(s:List (Fin 4)):Prop:=
  ∀j,P.lo j≤x j∧x j+(s.count j:ℤ)≤P.hi j

theorem actualAxialTailIn432(P:Rect)(x:Index)(i:Fin 4)(s:List (Fin 4))
    (h:actualAxialPathIn432 P x (i::s)):
    actualAxialPathIn432 P (x+actualAxisUnit432 i) s:=by
  intro j
  have hh:=h j
  by_cases he:j=i
  · subst j
    simp [actualAxisUnit432,Pi.add_apply,List.count_cons] at hh ⊢
    constructor <;> omega
  · simpa [actualAxisUnit432,Pi.add_apply,List.count_cons,he,Ne.symm he] using hh

theorem actualAxialSameCountIn432(P:Rect)(x:Index)(s t:List (Fin 4))
    (h:actualAxialPathIn432 P x s)(hCount:∀j,s.count j=t.count j):
    actualAxialPathIn432 P x t:=by
  intro j
  have hh:=h j
  rw [hCount j] at hh
  exact hh

/-- All four lifted vertices of the swapped positive unit square
are truly in P under the actual monotone bound. -/
theorem actualAxialSwapSquareInside432(P:Rect)(x:Index)(j i:Fin 4)(s:List (Fin 4))
    (hne:j≠i)(h:actualAxialPathIn432 P x (j::i::s)):
    integralContains432 P x ∧
    integralContains432 P (x+actualAxisUnit432 j) ∧
    integralContains432 P (x+actualAxisUnit432 i) ∧
    integralContains432 P (x+actualAxisUnit432 j+actualAxisUnit432 i):=by
  have hSwap:actualAxialPathIn432 P x (i::j::s):=
    actualAxialSameCountIn432 P x _ _ h (fun k=>by
      simp [List.count_cons,Nat.add_comm,Nat.add_left_comm])
  have h1:=actualAxialTailIn432 P x j _ h
  have h2:=actualAxialTailIn432 P x i _ hSwap
  have h3:=actualAxialTailIn432 P (x+actualAxisUnit432 j) i s h1
  refine ⟨?_,?_,?_,?_⟩ <;> intro k
  · have hh:=h k;omega
  · have hh:=h1 k;omega
  · have hh:=h2 k;omega
  · have hh:=h3 k;omega

/-- Move a final new positive i step across the existing suffix.
Each existing suffix direction differs from i; exact cost length
times original physical plaquette cap. All swapped squares in P. -/
theorem actualAxialMoveAppend432(P:Rect)(V:ActualFiniteSU2OverlapU01.Config n)
    (τ:ℝ)(hτ:0≤τ)
    (hSmall:∀x j i,j≠i→integralContains432 P x→
      integralContains432 P (x+actualAxisUnit432 j)→
      integralContains432 P (x+actualAxisUnit432 i)→
      integralContains432 P (x+actualAxisUnit432 j+actualAxisUnit432 i)→
      chord (plaquetteGroup V (actualPhysicalMeshSite432 x) j i)≤τ)
    (i:Fin 4)(x:Index)(s:List (Fin 4))
    (hS:∀j∈s,j≠i)(hIn:actualAxialPathIn432 P x (s++[i])):
    chord (actualAxialPathProduct432 V x (s++[i])*
      (actualAxialPathProduct432 V x (i::s))⁻¹)≤(s.length:ℝ)*τ:=by
  induction s generalizing x with
  | nil=>simp [ActualRepairLocalNet851.chordOne]
  | cons j s ih=>
    have hji:j≠i:=hS j (by simp)
    have hTail:=actualAxialTailIn432 P x j (s++[i]) hIn
    have hIH:=ih (x+actualAxisUnit432 j) (fun k hk=>hS k (by simp [hk])) hTail
    have hSwapIn:actualAxialPathIn432 P x (j::i::s):=
      actualAxialSameCountIn432 P x _ _ hIn (fun k=>by
        simp [List.count_cons,List.count_append,Nat.add_comm,Nat.add_left_comm])
    obtain ⟨hX,hJ,hI,hJI⟩:=actualAxialSwapSquareInside432 P x j i s hji hSwapIn
    let A:=actualAxialPathProduct432 V x ((j::s)++[i])
    let B:=actualAxialPathProduct432 V x (j::i::s)
    let C:=actualAxialPathProduct432 V x (i::j::s)
    have hAB:chord (A*B⁻¹)≤(s.length:ℝ)*τ:=by
      have hh:=actualAxialPrefixChord432 V x [j] (s++[i]) (i::s)
      simpa [A,B,actualAxialPathEnd432] using hh.trans_le hIH
    have hBC:chord (B*C⁻¹)≤τ:=by
      dsimp [B,C]
      rw [actualAxialSwapChord432]
      exact hSmall x j i hji hX hJ hI hJI
    have he:A*C⁻¹=(A*B⁻¹)*(B*C⁻¹):=by group
    change chord (A*C⁻¹)≤_
    rw [he]
    exact (nativeChordMul _ _).trans (by simp only [List.length_cons,Nat.cast_add,Nat.cast_one];nlinarith)

#print axioms actualAxialSwapChord432
#print axioms actualAxialMoveAppend432
end
end XuGap.ActualRepairRectCuts432
