# Concrete sixteen odd-current terminal tickets and Account (exact source candidate)

Companion B1-ActualConcreteFilledOddSixteenWord-SourceAccount-Funded-dec31. D01 narrow mathematical ACCEPT §§1,3,4. U10 terminal physical exact note peer-accepted. Original native #1766 FilledTickets, FilledAccount and Sheet signatures. This code charges **literal stage record IDs** to actual root and generation level; it does not assume a finite universe of all histories or duplicate equal numerical coefficients. Finite selected terminal exponent truncation only. The scope is ORIGINAL U01 same-grid massless AP physical trajectory, not doubled target hard2. Prior B1 route algebra combinatorics applies; original bare Wilson/repair used at original first stage. No native replay.

```lean
import XuGap.FilledLeafSources
noncomputable section
open scoped Classical
namespace XuGap.Filled.ActualConcreteOddSixteenTickets432

variable (D:ℕ→Sheet (Fin 16))
/-- A literal selected terminal exponent occurrence, with stage ID.
The stage index itself contains emitted vs retained kind and actual
numbered source record key; no quotient by numeric value. -/
abbrev FinalKey := Σ l:ℕ,(D l).index

def finalEntry (q:FinalKey D):Entry (Fin 16):=(D q.1).x q.2

variable (rootOf:∀l,(D l).index→(D l).root)

def indexAt (s:Finset (FinalKey D))(l:ℕ)
    (hLevel:∀j∈s,j.1=l)(j:↥s):(D l).index :=
  cast (congrArg (fun l=>(D l).index) (hLevel j.1 j.property)) j.1.2

theorem indexAt_exact (s:Finset (FinalKey D))(l:ℕ)
    (hLevel:∀j∈s,j.1=l)(j:↥s):
    finalEntry D j.1=(D l).x (indexAt D s l hLevel j):=by
  rcases j with ⟨⟨l',i⟩,hj⟩
  have h:l'=l:=hLevel ⟨l',i⟩ hj
  subst l'
  rfl

theorem indexAt_injective (s:Finset (FinalKey D))(l:ℕ)
    (hLevel:∀j∈s,j.1=l):
    Function.Injective (indexAt D s l hLevel):=by
  rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩ h
  have ha':a=l:=hLevel ⟨a,i⟩ ha
  have hb':b=l:=hLevel ⟨b,j⟩ hb
  subst a
  subst b
  apply Subtype.ext
  have e:i=j:=by simpa [indexAt] using h
  subst j
  rfl

/-- Actual ticket for a finite same-stage selection. Count actual roots
by the true physical stage site bank, not number of entries. -/
def sameStageTickets [∀l,Fintype (D l).root]
    (s:Finset (FinalKey D))(l:ℕ)(hLevel:∀j∈s,j.1=l)
    (E:(D l).root→Set (D l).index)(V:ℝ)
    (hEligible:∀j:↥s,indexAt D s l hLevel j∈
      E (rootOf l (indexAt D s l hLevel j)))
    (hVolume:(Fintype.card ((D l).root):ℝ)≤V):
    Tickets s (finalEntry D) (D l) E V where
  z:=fun j=>rootOf l (indexAt D s l hLevel j)
  i:=indexAt D s l hLevel
  exact_entry:=indexAt_exact D s l hLevel
  eligible:=hEligible
  unique:=fun a b _ h=>indexAt_injective D s l hLevel h
  count:=by
    have hc := Finset.card_le_univ
      (s.attach.image (fun j=>rootOf l (indexAt D s l hLevel j)))
    have hc':(↑(s.attach.image (fun j=>rootOf l (indexAt D s l hLevel j))).card:ℝ)≤
        Fintype.card ((D l).root):=by exact_mod_cast hc
    exact hc'.trans hVolume

def terminalSelection (s:Finset (FinalKey D))(t:ℕ):Finset (FinalKey D):=
  s.filter (fun j=>j.1=t ∧ (finalEntry D j).labels.card=1)

def mixedSelection (s:Finset (FinalKey D))(l:ℕ):Finset (FinalKey D):=
  s.filter (fun j=>j.1=l ∧ 2≤(finalEntry D j).labels.card)

theorem terminalLevel (s:Finset (FinalKey D))(t:ℕ):
    ∀j∈terminalSelection D s t,j.1=t:=fun _ hj=>(Finset.mem_filter.mp hj).2.1
theorem mixedLevel (s:Finset (FinalKey D))(l:ℕ):
    ∀j∈mixedSelection D s l,j.1=l:=fun _ hj=>(Finset.mem_filter.mp hj).2.1

variable {S:Scale}{B:Data}(P:Plan S B)
variable [∀l,Fintype (D l).root]

/-- For the concrete sixteen lowest odd word, singleton scalar shifts
and pending singleton subtractions identically vanish; cross local
subtractions vanish by disjoint closed profiles. Every selected
terminal exponent occurrence is therefore either terminal singleton
array or cross retained-at-terminal / emitted-at-own-level. The actual
source selection must enforce these kinds, not include all stage
entries in this finite set. -/
def concreteAccount (N cells:ℕ)(s:Finset (FinalKey D))
    (ht:B.t≤N)(hp:1≤S.p)(hM:0≤B.M)
    (hFinal:∀j∈s,(j.1=B.t ∧ (finalEntry D j).labels.card=1) ∨
      (j.1≤N ∧ 2≤(finalEntry D j).labels.card))
    (hLocal:∀l i,((D l).x i).labels.card=1→i∈(D l).localSet (rootOf l i))
    (hCross:∀l i,2≤((D l).x i).labels.card→i∈(D l).crossSet (rootOf l i))
    (hVolume:∀l≤N,(Fintype.card ((D l).root):ℝ)≤cells*B.v*Real.exp (4*S.d l)):
    Account P D N cells s (finalEntry D) where
  rem:=∅
  terminal:=terminalSelection D s B.t
  mix:=mixedSelection D s
  cover:=by
    intro j hj
    rcases hFinal j hj with h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hj,h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j.1,Finset.mem_range.mpr (Nat.lt_succ_of_le h.1),
          Finset.mem_filter.mpr ⟨hj,rfl,h.2⟩⟩)
  scalars:=by simp; positivity
  degree:=by
    intro j hj
    rw [(Finset.mem_filter.mp hj).2.2]
    exact hp
  single:=by
    apply sameStageTickets D rootOf (terminalSelection D s B.t) B.t
      (terminalLevel D s B.t) (D B.t).localSet _
    · intro j
      apply hLocal
      rw [←indexAt_exact D (terminalSelection D s B.t) B.t
        (terminalLevel D s B.t) j]
      exact (Finset.mem_filter.mp j.property).2.2
    · exact hVolume B.t ht
  mixed:=by
    intro l hl
    apply sameStageTickets D rootOf (mixedSelection D s l) l
      (mixedLevel D s l) (D l).crossSet _
    · intro j
      apply hCross
      rw [←indexAt_exact D (mixedSelection D s l) l (mixedLevel D s l) j]
      exact (Finset.mem_filter.mp j.property).2.2
    · exact hVolume l hl

end XuGap.Filled.ActualConcreteOddSixteenTickets432
```

Check syntax on eventual replay: hc' in sameStageTickets cast parenthesization can simply be `((s.attach.image (...)).card:ℝ) ≤ (Fintype.card ((D l).root):ℝ)`. For concreteAccount.cover Finset.union associativity parser left-associates as (∅∪terminal)∪biUnion mix, as previous exact Account field; if parser right-associates use simp [Finset.mem_union] and Or witnesses. scalars after simp expects 0≤cells*B.M, exact mul_nonneg (Nat.cast_nonneg _) hM if positivity cannot infer. degree labels.card cast rewrite and norm_num then hp. Actual hFinal from selected exponent chronology (retained G only at t, mixed W only at own l≥t, no singleton W), not from an arbitrary stage family. hLocal/hCross definitional concreteSheet previous source. hVolume exact original V_l=d⁴ a0^{-4} M0,l⁴, cells=(d/ℓ)^4=16, B.v=(ℓ/a0)^4, S.d=log M0,l; unit site count finite periodic grid. Distinct literal stage IDs imply exact Tickets.injectivity even if coefficient equality. Rem empty by concrete odd singleton parity and cross separated profiles. Same source actions from U10 and exact physical root/field order dictionary. No native replay, no proof score.