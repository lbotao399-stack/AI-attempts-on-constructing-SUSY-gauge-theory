import ActualOldSharpNativeCurvatureSpinIntertwine432

/-! Exact native spin-basis/site block for actual reflection and
axis exchange. Their raw link geometry and spin matrices are
the existing all-AP physical generators; no guessed phase or
independent signed channel. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 SeaTranslations ActualU1BlockShiftU01 ActualU1WilsonFrameU01
open scoped Matrix
variable {n:ℕ}[NeZero n]

theorem actualOldSpinSitesBlock432(p:Equiv.Perm (Site n))(v:Normal):
    (composeMove (spin v) (sites p)).V=
      blockShift p (fun _=>fiberSpin (reflectSpin v)):=by
  change liftSpin (reflectSpin v)*blockShift p (fun _=>(1:FiberM))=_
  rw [liftSpin_block,blockShift_mul]
  simp [Equiv.refl_trans]

theorem actualOldMirrorSpinBlock432(μ:Fin 4):
    (reflection (n:=n) μ).basis.V=
      blockShift (reversePerm μ) (fun _=>fiberSpin (reflectSpin (clifford μ))):=
  actualOldSpinSitesBlock432 (reversePerm μ) (clifford μ)

theorem actualOldExchangeSpinBlock432{i j:Fin 4}(h:i≠j):
    (exchangeAxes (n:=n) h).basis.V=
      blockShift (siteAxes (Equiv.swap i j)) (fun _=>fiberSpin (reflectSpin (bisector h))):=
  actualOldSpinSitesBlock432 (siteAxes (Equiv.swap i j)) (bisector h)

theorem actualOldSpinSitesEntry432(p:Equiv.Perm (Site n))(v:Normal)
    (x y:Site n)(l k:Fin 4)(a b:Fin 3):
    (composeMove (spin v) (sites p)).V (x,l,a) (y,k,b)=
      if y=p x∧a=b then reflectSpin v l k else 0:=by
  rw [actualOldSpinSitesBlock432]
  by_cases hy:y=p x <;> by_cases hc:a=b <;>
    simp [blockShift,hy,hc,fiberSpin,Matrix.kronecker_apply,Matrix.one_apply]

theorem actualOldMirrorSpinEntry432(μ:Fin 4)(x y:Site n)(l k:Fin 4)(a b:Fin 3):
    (reflection μ).basis.V (x,l,a) (y,k,b)=
      if y=reverseSite μ x∧a=b then reflectSpin (clifford μ) l k else 0:=
  actualOldSpinSitesEntry432 (reversePerm μ) (clifford μ) x y l k a b

theorem actualOldExchangeSpinEntry432{i j:Fin 4}(h:i≠j)
    (x y:Site n)(l k:Fin 4)(a b:Fin 3):
    (exchangeAxes h).basis.V (x,l,a) (y,k,b)=
      if y=relabel (Equiv.swap i j) x∧a=b then reflectSpin (bisector h) l k else 0:=
  actualOldSpinSitesEntry432 (siteAxes (Equiv.swap i j)) (bisector h) x y l k a b

end
end XuGap
