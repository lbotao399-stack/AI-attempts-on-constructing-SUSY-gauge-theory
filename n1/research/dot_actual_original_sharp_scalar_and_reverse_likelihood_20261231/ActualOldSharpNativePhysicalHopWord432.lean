import ActualOldSharpOperatorRowsMove432

/-! Actual old physical oriented route: product of literal
native AP adjoint-colour shift matrices. Negative step is
the adjoint of the same stored positive shift. Generator
acts on true steps (including reflection reversal); exact
full matrix and source-row transform, no unsigned seam
replacement. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 SeaTranslations
open scoped Matrix
variable {n:ℕ}[NeZero n]
abbrev ActualOldPhysicalHopLetter432:=Sum (Fin 4) (Fin 4)

def actualOldPhysicalHop432(U:Config n):ActualOldPhysicalHopLetter432→Op n
  | .inl i=>shift U i
  | .inr i=>star (shift U i)

def actualOldPhysicalHopWord432(U:Config n):List ActualOldPhysicalHopLetter432→Op n
  | []=>1
  | a::p=>actualOldPhysicalHop432 U a*actualOldPhysicalHopWord432 U p

def actualOldMirrorHopLetter432(μ:Fin 4):ActualOldPhysicalHopLetter432→ActualOldPhysicalHopLetter432
  | .inl i=>if i=μ then .inr i else .inl i
  | .inr i=>if i=μ then .inl i else .inr i

def actualOldExchangeHopLetter432(a b:Fin 4):ActualOldPhysicalHopLetter432→ActualOldPhysicalHopLetter432
  | .inl i=>.inl (Equiv.swap a b i)
  | .inr i=>.inr (Equiv.swap a b i)

theorem actualOldPhysicalHopTranslate432(U:Config n)(ν:Fin 4)(a:ActualOldPhysicalHopLetter432):
    (translation ν).basis.actOp (actualOldPhysicalHop432 U a)=
      actualOldPhysicalHop432 (step ν U) a:=by
  cases a with
  | inl i=>exact axesStep_shift U ν i
  | inr i=>rw [actualOldPhysicalHop432,BasisMove.act_star]; exact congrArg star (axesStep_shift U ν i)

theorem actualOldPhysicalHopReflect432(U:Config n)(μ:Fin 4)(a:ActualOldPhysicalHopLetter432):
    (reflection μ).basis.actOp (actualOldPhysicalHop432 U a)=
      actualOldPhysicalHop432 (mirrored μ U) (actualOldMirrorHopLetter432 μ a):=by
  cases a with
  | inl i=>
    by_cases h:i=μ
    · subst i
      simpa [actualOldPhysicalHop432,actualOldMirrorHopLetter432,reflection] using mirror_parallel U μ
    · simpa [actualOldPhysicalHop432,actualOldMirrorHopLetter432,reflection,h] using mirror_side U h
  | inr i=>
    by_cases h:i=μ
    · subst i
      simp only [actualOldPhysicalHop432,actualOldMirrorHopLetter432,if_pos rfl,
        BasisMove.act_star,reflection,mirror_parallel,star_star]
    · simp only [actualOldPhysicalHop432,actualOldMirrorHopLetter432,h,if_false,
        BasisMove.act_star,reflection,mirror_side U h]

theorem actualOldPhysicalHopExchange432(U:Config n){i j:Fin 4}(h:i≠j)
    (a:ActualOldPhysicalHopLetter432):
    (exchangeAxes h).basis.actOp (actualOldPhysicalHop432 U a)=
      actualOldPhysicalHop432 (renameLinks (Equiv.swap i j) U) (actualOldExchangeHopLetter432 i j a):=by
  have hs(k:Fin 4):(interchange h).actOp (shift U k)=
      shift (renameLinks (Equiv.swap i j) U) (Equiv.swap i j k):=by
    simpa using swap_shift h U (Equiv.swap i j k)
  cases a with
  | inl k=>exact hs k
  | inr k=>rw [actualOldPhysicalHop432,BasisMove.act_star]; exact congrArg star (hs k)

theorem actualOldPhysicalHopWordMove432(g:Symmetry n)(U:Config n)
    (f:ActualOldPhysicalHopLetter432→ActualOldPhysicalHopLetter432)
    (h:∀a,g.basis.actOp (actualOldPhysicalHop432 U a)=actualOldPhysicalHop432 (g.move U) (f a))
    (p:List ActualOldPhysicalHopLetter432):
    g.basis.actOp (actualOldPhysicalHopWord432 U p)=
      actualOldPhysicalHopWord432 (g.move U) (p.map f):=by
  induction p with
  | nil=>simp [actualOldPhysicalHopWord432,BasisMove.act_one]
  | cons a p ih=>simp only [actualOldPhysicalHopWord432,List.map_cons,map_mul,h,ih]

end
end XuGap
