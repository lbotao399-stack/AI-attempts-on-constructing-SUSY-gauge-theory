import ActualOldSharpNativeOnsiteSpinSourceTransform432

/-! Exact actual original raw curvature/current source row
under native all-AP reflection or axis exchange. Site and
spin basis from literal native source, one vector-direction
sign only when reflecting the current direction, no fit.
Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldCurrentSpinReflectIntertwine432(U:Config n)(x:Site n)(μ ρ:Fin 4)(a:Fin 3):
    reflectSpin (clifford μ)*(curvatureSpin U (reverseSite μ x) a*gammaSpin ρ)=
      ((actualOldMirrorAxisSign432 μ ρ:ℝ):ℂ) •
        (curvatureSpin (mirrored μ U) x a*gammaSpin ρ)*reflectSpin (clifford μ):=by
  rw [←Matrix.mul_assoc,actualOldCurvatureSpinReflectIntertwine432,
    Matrix.mul_assoc,actualOldReflectionSpinGamma432,mul_smul_comm,smul_mul_assoc,Matrix.mul_assoc]

theorem actualOldCurrentSpinExchangeIntertwine432(U:Config n)(x:Site n){i j:Fin 4}(h:i≠j)
    (ρ:Fin 4)(a:Fin 3):
    reflectSpin (bisector h)*(curvatureSpin U (relabel (Equiv.swap i j) x) a*
      gammaSpin (Equiv.swap i j ρ))=
      (curvatureSpin (renameLinks (Equiv.swap i j) U) x a*gammaSpin ρ)*reflectSpin (bisector h):=by
  rw [←Matrix.mul_assoc,actualOldCurvatureSpinExchangeIntertwine432 U x h,
    Matrix.mul_assoc,actualOldExchangeSpinGamma432 h,Matrix.mul_assoc]

theorem actualOldTraceRowReflectPhysical432(U:Config n)(x:Site n)(μ α:Fin 4):
    actualOldSourceRowsMove432 (reflection μ)
      (fun _ :Fin 1=>curvatureTraceRow U (reverseSite μ x) α) 0=
    actualOldOnsiteSpinRow432 x α
      (fun a=>star (reflectSpin (clifford μ))*curvatureSpin (mirrored μ U) x a):=by
  rw [actualOldOnsiteSpinTraceRead432]
  exact actualOldOnsiteSpinSourceTransform432 (reflection μ) (reversePerm μ)
    (reflectSpin (clifford μ)) (actualOldMirrorSpinEntry432 μ) x α _ _
    (by rw [reflect_star,reflect_square]) (by rw [reflect_star,reflect_square])
    (fun a=>actualOldCurvatureSpinReflectIntertwine432 U x μ a)

theorem actualOldCurrentRowReflectPhysical432(U:Config n)(x:Site n)(μ ρ α:Fin 4):
    actualOldSourceRowsMove432 (reflection μ)
      (fun _ :Fin 1=>supercurrentRow U (reverseSite μ x) ρ α) 0=
    actualOldOnsiteSpinRow432 x α (fun a=>star (reflectSpin (clifford μ))*
      (((actualOldMirrorAxisSign432 μ ρ:ℝ):ℂ) •
        (curvatureSpin (mirrored μ U) x a*gammaSpin ρ))):=by
  rw [actualOldOnsiteSpinCurrentRead432]
  exact actualOldOnsiteSpinSourceTransform432 (reflection μ) (reversePerm μ)
    (reflectSpin (clifford μ)) (actualOldMirrorSpinEntry432 μ) x α _ _
    (by rw [reflect_star,reflect_square]) (by rw [reflect_star,reflect_square])
    (fun a=>actualOldCurrentSpinReflectIntertwine432 U x μ ρ a)

theorem actualOldTraceRowExchangePhysical432(U:Config n)(x:Site n){i j:Fin 4}(h:i≠j)(α:Fin 4):
    actualOldSourceRowsMove432 (exchangeAxes h)
      (fun _ :Fin 1=>curvatureTraceRow U (relabel (Equiv.swap i j) x) α) 0=
    actualOldOnsiteSpinRow432 x α (fun a=>star (reflectSpin (bisector h))*
      curvatureSpin (renameLinks (Equiv.swap i j) U) x a):=by
  rw [actualOldOnsiteSpinTraceRead432]
  exact actualOldOnsiteSpinSourceTransform432 (exchangeAxes h) (siteAxes (Equiv.swap i j))
    (reflectSpin (bisector h)) (actualOldExchangeSpinEntry432 h) x α _ _
    (by rw [reflect_star,reflect_square]) (by rw [reflect_star,reflect_square])
    (fun a=>actualOldCurvatureSpinExchangeIntertwine432 U x h a)

theorem actualOldCurrentRowExchangePhysical432(U:Config n)(x:Site n){i j:Fin 4}(h:i≠j)(ρ α:Fin 4):
    actualOldSourceRowsMove432 (exchangeAxes h)
      (fun _ :Fin 1=>supercurrentRow U (relabel (Equiv.swap i j) x) (Equiv.swap i j ρ) α) 0=
    actualOldOnsiteSpinRow432 x α (fun a=>star (reflectSpin (bisector h))*
      (curvatureSpin (renameLinks (Equiv.swap i j) U) x a*gammaSpin ρ)):=by
  rw [actualOldOnsiteSpinCurrentRead432]
  exact actualOldOnsiteSpinSourceTransform432 (exchangeAxes h) (siteAxes (Equiv.swap i j))
    (reflectSpin (bisector h)) (actualOldExchangeSpinEntry432 h) x α _ _
    (by rw [reflect_star,reflect_square]) (by rw [reflect_star,reflect_square])
    (fun a=>actualOldCurrentSpinExchangeIntertwine432 U x h ρ a)

end
end XuGap
