import GsPositive
import GsSquare

/-!
# Continuous densities and the insertion against any lift
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X]
    [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

variable {μ : Measure X} {E : T.H → T.U.smooth}

theorem insert (s : Seed T) (b : AlgebraOf T S)
    (r : Readout T g μ) (e : Projection T E)
    (B : S) (A : localPoly T) (Z : S) (p : SectorLimit.LiftFor T E A.val Z.val) :
    ⟪(T.Ω : T.H),B.val (A.val T.Ω : T.H)⟫_ℂ = ∫ x, g B x * g Z x ∂μ := by
  have w := r.2.2 (B * Z)
  rw [map_mul] at w
  have a : Z.val T.Ω = (proj T (A.val T.Ω) : T.H) :=
    SectorLimit.lift_action s e p (unit_poly T)
  rw [← entries s ((b _).mp B.2),← a]
  exact w.symm

theorem recover (s : Seed T) (a : Graded T) (b : AlgebraOf T S)
    (r : Readout T g μ) (e : Projection T E) (F : localPoly T →ₗ[ℂ] ℂ)
    (f : C(X,ℝ)) (h : ∀ (A : localPoly T) (Z : S), SectorLimit.LiftFor T E A.val Z.val →
      F A = ∫ x, (f x : ℂ) * g Z x ∂μ) :
    Represents T F (g.symm (embedReal f)).val := by
  intro A
  obtain ⟨Z,z,k,d,l,p⟩ := SectorLimit.lift_exists s a e A.2
  let Y : S := ⟨Z,(b Z).mpr l.1⟩
  have u : SectorLimit.LiftFor T E A.val Y.val := ⟨z,k,d,l,p⟩
  rw [h A Y u,insert g s b r e _ _ Y u,g.apply_symm_apply]
  rfl

variable [CompactSpace X]

theorem density (s : Seed T) (a : Graded T) (b : AlgebraOf T S)
    (i : Isometry g) (r : Readout T g μ) : Density T g μ := by
  intro E e F c hc
  constructor
  · intro h
    obtain ⟨B,⟨p,k,d⟩,_⟩ := (representation s F c hc).mp h
    let Y : S := ⟨B,(b _).mpr p⟩
    let f : C(X,ℝ) := ⟨fun x => (g Y x).re,by fun_prop⟩
    refine ⟨f,⟨coordinate_interval g b i (B := Y) k,?_⟩,?_⟩
    · intro A Z w
      refine (d A).trans ((insert g s b r e Y A Z w).trans ?_)
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (· * g Z x) (coordinate_real g (B := Y) k x).symm
    · intro u t
      have l := recover g s a b r e F u t.2
      have j : g.symm (embedReal u) = Y :=
        Subtype.ext (DominatedState.unique s ((b _).mp (g.symm (embedReal u)).2) p l d)
      have y := congrArg g j
      rw [g.apply_symm_apply] at y
      apply ContinuousMap.ext
      exact fun x => congrArg Complex.re (ContinuousMap.congr_fun y x)
  · rintro ⟨f,⟨p,w⟩,_⟩
    exact dominated s ((b _).mp (g.symm (embedReal f)).2) (inverse_interval g i hc f p)
      (recover g s a b r e F f w)

#print axioms SectorSpectrum.insert
#print axioms SectorSpectrum.recover
#print axioms SectorSpectrum.density
end SectorSpectrum
