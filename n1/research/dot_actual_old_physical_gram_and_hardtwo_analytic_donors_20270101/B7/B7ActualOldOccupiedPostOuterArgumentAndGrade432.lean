import B7ActualOldOccupiedProtectedScalarPath432
import B7ActualOldShortGradedMayer432

/-! Original (11.8) physical per-argument outer profiles.
One product of radial profiles, not a profile of a global
combined radius. This new occupied post source uses actual
unmasked axial chart and exact radial Taylor identity, with
no extra Mayer or inverse coupling. Complete geometric
label/argument registration remains the caller's actual source.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- Numbered actual per-geometric-path numerical argument list.
Each argument is a whole physical three-vector. Even where
an argument vanishes, the original complete list is retained.
This is the numerical hull, not the full graph read support. -/
inductive ActualOldOccupiedOuterArgument432(N M:ℕ+)
  | coarse (e:Link M.val)
  | fine (e:Link N.val)

variable (h:ActualOldOccupiedShortAxialHull432 N M)
variable (L:ℕ)(V:Config M.val)(a:Link N.val×Fin 3→ℝ)

def actualOldOccupiedOuterArgumentValue432:
    ActualOldOccupiedOuterArgument432 N M→Fin 3→ℝ
  | .coarse e=>actualOldNumericalAxialB432 h.anchor h.route V e
  | .fine e=>actualOldNumericalRotatedA432 L h.anchor h.route V a e

def actualOldOccupiedOuterArgNorm432(e:ActualOldOccupiedOuterArgument432 N M):ℝ:=
  Real.sqrt (∑c:Fin 3,(actualOldOccupiedOuterArgumentValue432 h L V a e c)^2)

variable (args:List (ActualOldOccupiedOuterArgument432 N M))
variable (χout:ℝ→ℝ)(rout:ℝ)

/-- Actual one original χout per full physical argument.
χout is the original smooth radius profile at fixed delayed
scale; interface takes the radius already normalized by rout. -/
def actualOldOccupiedOuterProduct432:ℝ:=
  (args.map (fun e=>χout (actualOldOccupiedOuterArgNorm432 h L V a e/rout))).prod

theorem actualOldOccupiedOuterProductOne432
    (hr:0<rout)(hOne:∀u∈Set.Icc 0 1,χout u=1)
    (harg:∀e∈args,actualOldOccupiedOuterArgNorm432 h L V a e≤rout):
    actualOldOccupiedOuterProduct432 h L V a args χout rout=1:=by
  unfold actualOldOccupiedOuterProduct432
  apply List.prod_eq_one
  intro q hq
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hq
  apply hOne
  exact ⟨div_nonneg (Real.sqrt_nonneg _) hr.le,(div_le_one hr).2 (harg e he)⟩

/-- Exact protected zero-wave grading of the true signed
actual scalar or resolved full-color graph entry. Unlike
the gauge C2/row grade source there is a genuine linear
term, and no minus sign or β inserted. At profile0 the
whole value is zero. -/
def actualOldOccupiedPostShortGrade432(f:ℝ→ℂ)(outer:ℝ):Fin 3→ℂ
  | ⟨0,_⟩=>if outer=0 then 0 else (outer:ℂ)*actualOldShortTaylor432 f 1
  | ⟨1,_⟩=>if outer=0 then 0 else (outer:ℂ)*actualOldShortTaylor432 f 2
  | _=>if outer=0 then 0 else (outer:ℂ)*actualOldShortRemainder432 f 2

theorem actualOldOccupiedPostShortGrade_sum432(f:ℝ→ℂ)(outer:ℝ)
    (hflat:actualOldShortTaylor432 f 0=0):
    (∑i:Fin 3,actualOldOccupiedPostShortGrade432 f outer i)=
      (outer:ℂ)*f 1:=by
  by_cases h:outer=0
  · simp [actualOldOccupiedPostShortGrade432,h]
  · simp [Fin.sum_univ_three,actualOldOccupiedPostShortGrade432,h,
      actualOldShortRemainder432,Finset.sum_range_succ,hflat]
    ring

/-- The grade polynomial is the actual coefficient, not
a scalar Mayer exp−1. Feed it to the existing numbered
exterior exponent-copy product exactly once. -/
def actualOldOccupiedPostGradePolynomial432(q:Fin 3→ℂ)(ζ:ℂ):ℂ:=
  ∑i:Fin 3,ζ^(i.val+1)*q i

theorem actualOldOccupiedPostGradeOne432(f:ℝ→ℂ)(outer:ℝ)
    (hflat:actualOldShortTaylor432 f 0=0):
    actualOldOccupiedPostGradePolynomial432 (actualOldOccupiedPostShortGrade432 f outer) 1=
      (outer:ℂ)*f 1:=by
  simpa [actualOldOccupiedPostGradePolynomial432] using
    actualOldOccupiedPostShortGrade_sum432 f outer hflat

end
end Step17Source.Occupied.Marked
