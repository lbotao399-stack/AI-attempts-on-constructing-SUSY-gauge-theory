import ActualCorrectedOwnerBoundaryReplayJan02
import ActualCorrectedPaddedStencilJan02
import ActualCorrectedRegionPrioritySourceJan02

/-! Cross-selected-subtype region identity: one intrinsic owner
raw set and one fixed physical priority/tie. Source-only native
candidate. Distinguish underlying stored-link choice from the
full dependent numbered word replay. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {Seed E G P : Type} [DecidableEq Seed] [LinearOrder P]

/-- The intrinsic priority is defined from the genuine raw owner
set under the fixed original physical tie order. -/
def actualIntrinsicRegionPriorityJan02 [LinearOrder Seed]
    (u:Seed→ℝ)(C:Finset Seed)(h:C.Nonempty):ℝ×ₗ Seed :=
  toLex (u (C.min' h),C.min' h)

theorem actualIntrinsicPriorityReplayJan02 [LinearOrder Seed]
    (u:Seed→ℝ)(C D:Finset Seed)(hC:C.Nonempty)(hD:D.Nonempty)
    (h:C=D):
    actualIntrinsicRegionPriorityJan02 u C hC=
      actualIntrinsicRegionPriorityJan02 u D hD:=by
  subst D
  rfl

/-- A rank representation of the literal physical order. The
same region may have a different rank in another outer completion.
A rank-as-priority theorem must use *both* represented regions. -/
def actualIntrinsicRegionBeforeJan02
    (rho:E→Option P)(current:P)(after:Bool)(e:E):Prop :=
  match rho e with
  | none=>False
  | some p=>if after then p≤current else p<current

def actualIntrinsicRegionHybridJan02
    (rho:E→Option P)(current:P)(after:Bool)(F V:E→G)(e:E):G := by
  classical
  exact if actualIntrinsicRegionBeforeJan02 rho current after e then V e else F e

theorem actualIntrinsicRegionHybridReplayJan02
    (rho sigma:E→Option P)(a b:P)(after:Bool)(F V F' V':E→G)
    (e:E)(hR:rho e=sigma e)(hC:a=b)
    (hF:F e=F' e)(hV:V e=V' e):
    actualIntrinsicRegionHybridJan02 rho a after F V e=
      actualIntrinsicRegionHybridJan02 sigma b after F' V' e:=by
  classical
  subst b
  unfold actualIntrinsicRegionHybridJan02 actualIntrinsicRegionBeforeJan02
  rw [hR,hF,hV]

/-- Exact rank comparison on a finite sorted physical priority
roster; the outer rank offset disappears. A selected region
before j iff rank<j, after j iff rank<j+1. -/
theorem actualRankBeforeAfterJan02 {m:ℕ}{A:Type}
    (p:A→P)(rank:A→Fin m)
    (h:∀x y,rank x<rank y↔p x<p y)
    (x y:A):
    ((rank x).val < (rank y).val ↔ p x < p y) ∧
    ((rank x).val < (rank y).val+1 ↔ p x≤p y):=by
  constructor
  · exact h x y
  · have hlt:=h y x
    change (rank y).val < (rank x).val ↔ p y<p x at hlt
    constructor
    · intro hle
      exact le_of_not_gt (fun hp=>by have hn:=hlt.mpr hp; omega)
    · intro hle
      by_contra hn
      have hp:=hlt.mp (by omega)
      exact (not_lt_of_ge hle) hp

/-- A representative ordered read-list layout. The same proof
applies to the native opposite concatenation order, if used;
this is not a replacement of the original query decoder. -/
def actualIntrinsicRegionReadJan02 {Read:Type}
    (rho:E→Option P)(current:P)(after:Bool)
    (readF readV query:E→List Read)(e:E):List Read := by
  classical
  exact query e ++ if actualIntrinsicRegionBeforeJan02 rho current after e
    then readV e else readF e

theorem actualIntrinsicRegionReadReplayJan02 {Read:Type}
    (rho sigma:E→Option P)(a b:P)(after:Bool)
    (readF readV query readF' readV' query':E→List Read)
    (e:E)(hR:rho e=sigma e)(hC:a=b)
    (hF:readF e=readF' e)(hV:readV e=readV' e)(hQ:query e=query' e):
    actualIntrinsicRegionReadJan02 rho a after readF readV query e=
      actualIntrinsicRegionReadJan02 sigma b after readF' readV' query' e:=by
  classical
  subst b
  unfold actualIntrinsicRegionReadJan02 actualIntrinsicRegionBeforeJan02
  rw [hR,hF,hV,hQ]

end
end Step17Source.Occupied.Marked
