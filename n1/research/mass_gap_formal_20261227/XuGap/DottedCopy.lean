import XuGap.ScalarChannel

/-!
# Dotted tensor copies in the point representation

Specifying the transformation on pure powers determines the
behavior of the full image, including under the inverse rotation.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) (D : LeftCasimir P W)
variable {v₀ : V} {G : SpinSlots 1 (n+1) →ₗ[ℂ] V}

def PureDotted (R : PointLorentz C B) (G : SpinSlots 1 (n+1) →ₗ[ℂ] V) :=
  ∀ g d, R.act g (G (dottedMonomial n d)) = G (dottedMonomial n (dottedMap (B.matrix g) d))

theorem PureDotted.stable (e : PureDotted R G) (g : Λ) (a : v₀ ∈ LinearMap.range G) :
    R.act g v₀ ∈ LinearMap.range G := by
  obtain ⟨x,rfl⟩ := a
  have b : Submodule.span ℂ (extremal 1 (n+1) '' univ) ≤
      (LinearMap.range G).comap ((R.act g).comp G) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,_,rfl⟩
    rw [← dottedMonomial_line]
    exact ⟨_,(e g _).symm⟩
  exact b (show x ∈ Submodule.span ℂ (extremal 1 (n+1) '' univ) from
    (extremal_span 1 (n+1) isOpen_univ univ_nonempty).symm ▸ Submodule.mem_top)

theorem PointParity.negative_field (a : P.sign s = -s) : C.HasParity true s := by
  apply MultipletChart.parity_iff.mpr
  refine ⟨fun i => ?_,Or.inl (P.label _ _)⟩
  have k := P.test i false s
  rw [a,map_neg,if_neg (by decide)] at k
  exact (smul_eq_zero.mp (show (2:ℂ) • F.smear i false s = 0 by
    rw [two_smul,← sub_neg_eq_add,k,sub_self])).resolve_left two_ne_zero

theorem PureDotted.tensor (e : PureDotted R G) (k : ∀ x, P.sign (G x) = -G x) :
    DottedTensor C B true G := by
  refine ⟨fun x => P.negative_field (k x),fun g d => ?_⟩
  rw [← e g d]
  exact R.field g _

#print axioms XuGap.PureDotted.stable
#print axioms XuGap.PointParity.negative_field
#print axioms XuGap.PureDotted.tensor

end XuGap
