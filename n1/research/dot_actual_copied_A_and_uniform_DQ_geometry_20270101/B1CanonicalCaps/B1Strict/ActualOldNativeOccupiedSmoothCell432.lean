import ActualHardTwoDiagonalHistorySymbol432
import OriginalActualNativeCanonicalLiftPath851
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
import Mathlib.Data.Int.ModEq

/-! Exact original source-only smooth four-draw cell column.
The definitions below are copied from ActualOccupiedSmoothAuxiliaryColumn432
and ActualOccupiedFreeCellCompressionSymbol432 at original HEAD
f6bc763ed669d83dbba7849abb14caa36ec9c257; no separate input symbol.
The analytic column contains exactly L^12 live original draws. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators Matrix

abbrev ActualSmoothOffsetChoice (L:ℕ):=Fin 4→Fin 4→Fin L
def actualSmoothTotalOffset (L:ℕ)(d:ActualSmoothOffsetChoice L):LiftVector:=
  fun i=>∑a:Fin 4,((d a i).val:ℤ)-4*(((L-1)/2:ℕ):ℤ)
abbrev ActualCellSpin (L:ℕ):=HistAlias L×Fin 4
def actualCellCentered (L:ℕ)(r:HistAlias L)(i:Fin 4):ℤ:=
  ((r i).val:ℤ)-(((L-1)/2:ℕ):ℤ)
def actualCellSmoothColumn (L:ℕ)(p:HistMomentum):
    Matrix (ActualCellSpin L) (Fin 4) ℂ:=
  fun a b=>if a.2=b then
    ((L:ℝ)*Real.sqrt L:ℝ)/(L:ℂ)^16*
    ∑d:ActualSmoothOffsetChoice L,
      if ∀i:Fin 4,(L:ℤ) ∣ actualCellCentered L a.1 i+actualSmoothTotalOffset L d i
      then Complex.exp (Complex.I*∑i,p i*
        (((actualCellCentered L a.1 i+actualSmoothTotalOffset L d i)/(L:ℤ):ℤ):ℂ))
      else 0
    else 0

def actualSmoothLive432(L:ℕ)(r:HistAlias L):Type:=
  {d:ActualSmoothOffsetChoice L//∀i:Fin 4,(L:ℤ)∣actualCellCentered L r i+actualSmoothTotalOffset L d i}
noncomputable instance (L:ℕ)(r:HistAlias L):Fintype (actualSmoothLive432 L r):=by
  unfold actualSmoothLive432
  exact Fintype.ofFinite _

def actualSmoothFirstThree432(L:ℕ)(r:HistAlias L)(d:actualSmoothLive432 L r):Fin 3→Fin 4→Fin L:=
  fun j=>d.val j.castSucc

theorem actualSmoothFirstThreeInjective432(L:ℕ)(hL:0<L)(r:HistAlias L):
    Function.Injective (actualSmoothFirstThree432 L r):=by
  intro d e h
  apply Subtype.ext
  funext j i
  refine Fin.lastCases ?_ (fun k=>?_) j
  · change d.val 3 i=e.val 3 i
    have h0:=congrFun (congrFun h 0) i
    have h1:=congrFun (congrFun h 1) i
    have h2:=congrFun (congrFun h 2) i
    change d.val 0 i=e.val 0 i at h0
    change d.val 1 i=e.val 1 i at h1
    change d.val 2 i=e.val 2 i at h2
    have hd:(L:ℤ)∣((d.val 3 i).val:ℤ)-((e.val 3 i).val:ℤ):=by
      have hh:=Int.dvd_sub (d.property i) (e.property i)
      convert hh using 1
      unfold actualSmoothTotalOffset
      simp only [Fin.sum_univ_four,h0,h1,h2]
      ring
    have he:=Int.modEq_of_dvd hd
    change ((e.val 3 i).val:ℤ)%(L:ℤ)=((d.val 3 i).val:ℤ)%(L:ℤ) at he
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (e.val 3 i).isLt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (d.val 3 i).isLt)] at he
    exact Fin.ext (by exact_mod_cast he.symm)
  · exact congrFun (congrFun h k) i

theorem actualSmoothLiveCardUpper432(L:ℕ)(hL:0<L)(r:HistAlias L):
    Fintype.card (actualSmoothLive432 L r)≤L^12:=by
  have h:=Fintype.card_le_of_injective _ (actualSmoothFirstThreeInjective432 L hL r)
  simpa [Fintype.card_fun,←pow_mul] using h

theorem actualSmoothFirstThreeSurjective432(L:ℕ)(hL:0<L)(r:HistAlias L):
    Function.Surjective (actualSmoothFirstThree432 L r):=by
  intro d
  let target:Fin 4→ℤ:=fun i=>4*(((L-1)/2:ℕ):ℤ)-actualCellCentered L r i-∑j:Fin 3,((d j i).val:ℤ)
  have hLz:0<(L:ℤ):=by exact_mod_cast hL
  have hz0:∀i,0≤target i%(L:ℤ):=fun i=>Int.emod_nonneg _ hLz.ne'
  have hz1:∀i,target i%(L:ℤ)<(L:ℤ):=fun i=>Int.emod_lt_of_pos _ hLz
  let last:Fin 4→Fin L:=fun i=>⟨(target i%(L:ℤ)).toNat,by
    have hh:=hz1 i
    rw [←Int.toNat_of_nonneg (hz0 i)] at hh
    exact_mod_cast hh⟩
  have hlast:∀i,((last i).val:ℤ)=target i%(L:ℤ):=fun i=>Int.toNat_of_nonneg (hz0 i)
  let e:ActualSmoothOffsetChoice L:=Fin.lastCases last d
  have h0:e 0=d 0:=rfl
  have h1:e 1=d 1:=rfl
  have h2:e 2=d 2:=rfl
  have h3:e 3=last:=rfl
  have he:∀i:Fin 4,(L:ℤ)∣actualCellCentered L r i+actualSmoothTotalOffset L e i:=by
    intro i
    have hh:actualCellCentered L r i+actualSmoothTotalOffset L e i=
      target i%(L:ℤ)-target i:=by
      unfold actualSmoothTotalOffset
      rw [Fin.sum_univ_four,h0,h1,h2,h3,hlast]
      unfold target
      rw [Fin.sum_univ_three]
      ring
    rw [hh]
    refine ⟨-(target i/(L:ℤ)),?_⟩
    have hh2:=Int.emod_add_mul_ediv (target i) (L:ℤ)
    rw [mul_neg]
    linarith
  refine ⟨⟨e,he⟩,?_⟩
  funext j i
  simp [actualSmoothFirstThree432,e]

theorem actualSmoothLiveCardExact432(L:ℕ)(hL:0<L)(r:HistAlias L):
    Fintype.card (actualSmoothLive432 L r)=L^12:=by
  have e:=Equiv.ofBijective (actualSmoothFirstThree432 L r)
    ⟨actualSmoothFirstThreeInjective432 L hL r,actualSmoothFirstThreeSurjective432 L hL r⟩
  simpa [Fintype.card_fun,←pow_mul] using Fintype.card_congr e


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualSmoothFirstThreeInjective432
#print axioms Step17Source.Occupied.Marked.actualSmoothLiveCardUpper432

#print axioms Step17Source.Occupied.Marked.actualSmoothLiveCardExact432
