import XuGap.FieldWords

/-!
# Restriction to field words commutes with the physical identities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet G V τ} {U : SpinStress V} {M : V →ₛₗ[starRingEnd ℂ] V}
variable (P : FieldCore F U M)

def FieldCore.fields : PointMultiplet G P.K τ where
  fz := F.fz
  cX := F.cX
  common := F.common
  smear f t := (F.smear f t).comp P.K.subtype
  detects h := Subtype.ext (F.detects h)
  Q i := (F.Q i).restrict (P.charge i)
  bar i := (F.bar i).restrict (P.bar i)
  deriv i j := (F.deriv i j).restrict (P.deriv i j)
  hQ f t i v := F.hQ f t i v
  hbar f t i v := F.hbar f t i v
  hd f t i k v := F.hd f t i k v
  J i j := ⟨F.J i j,P.axial i j⟩
  X := ⟨F.X,P.anomaly⟩
  Xstar := ⟨F.Xstar,P.conjugate⟩
  Bstar := ⟨F.Bstar,P.primitive⟩
  hJ := F.hJ
  hX := F.hX
  hStar := F.hStar
  hEven := F.hEven
  curl := F.curl

def FieldCore.stressField : SpinStress P.K := fun i j => ⟨U i j,P.stress i j⟩

def FieldCore.dagger : P.K →ₛₗ[starRingEnd ℂ] P.K :=
  LinearMap.codRestrict P.K (M.comp P.K.subtype) (fun x => P.star x x.2)

theorem FieldCore.dagger_law (h : FieldDagger F M) : FieldDagger P.fields P.dagger where
  adj f t v := h.adj f t v
  derivative i j v := Subtype.ext (h.derivative i j v)

theorem FieldCore.stress_star (h : ∀ x y, M (U x y) = U x.swap y.swap)
    (x y : SpinSlot) : P.dagger (P.stressField x y) = P.stressField x.swap y.swap :=
  Subtype.ext (h x y)

theorem FieldCore.stress_identity {a : ℂ} (h : F.rightHook.StressIdentity U a) :
    P.fields.rightHook.StressIdentity P.stressField a := by
  intro b i z
  exact Subtype.ext (h b i z)

theorem FieldCore.tensor {κ : ℝ} {l : ℂ} :
    tensorMap P.K.subtype (P.fields.tensor P.stressField κ l) = F.tensor U κ l := by
  rw [PointMultiplet.tensor,hookProject_map,PointMultiplet.rawTensor,hookRaw_map]
  rfl

theorem FieldCore.component (κ : ℝ) (l : ℂ) (i j k : Fin 4) :
    P.K.subtype (cartesian (P.fields.tensor P.stressField κ l) i j k) =
      cartesian (F.tensor U κ l) i j k := by
  simp only [cartesian,pauliRead_map]
  exact congrArg (fun B => cartesian B i j k) (P.tensor (κ := κ) (l := l))

#print axioms XuGap.FieldCore.dagger_law
#print axioms XuGap.FieldCore.stress_star
#print axioms XuGap.FieldCore.stress_identity
#print axioms XuGap.FieldCore.tensor
#print axioms XuGap.FieldCore.component

end XuGap
