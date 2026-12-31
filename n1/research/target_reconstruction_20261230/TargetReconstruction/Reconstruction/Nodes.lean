import TargetReconstruction.Statements
import LatticeDag.FieldNodes

/-! # `Reconstruction` from the reconstruction theorems of the lattice package: statements

The donor theorems (`GoT`, `LatticeGap`, `LatticeDag`, `Recon`) have time at index `0`, words with Euclidean times that increase to the right,
and `x̂ = x₀ + x·σ`. This file has the change of coordinates and closed statements that lead from `Euclidean` to the axioms of the donors, and from
the theory of the donors to `Wightman` and `Regular`. Nothing is proved about them here. -/

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap LatticeDag.FieldNodes
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Coordinates -/

/-- Real time: `(x₀,x₁,x₂,x₃) ↦ (x₃,-x₀,-x₁,-x₂)`. Then `mink (toOld x) = x₃ - x·σ`. -/
def toOld : Space ≃ₗᵢ[ℝ] E4 where
  toFun x := !₂[x 3, -x 0, -x 1, -x 2]
  invFun x := !₂[-x 1, -x 2, -x 3, x 0]
  map_add' x y := by ext μ; fin_cases μ <;> simp [add_comm]
  map_smul' c x := by ext μ; fin_cases μ <;> simp
  left_inv x := by ext μ; fin_cases μ <;> simp
  right_inv x := by ext μ; fin_cases μ <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    simp [Fin.sum_univ_four]; ring

/-- Euclidean points: `(x₀,x₁,x₂,x₃) ↦ (-x₁,-x₂,-x₃,-x₀)`. The order of the times is reversed, and `euc x = -quaternion (point x)`. -/
def point (x : E4) : Space := !₂[-x 1, -x 2, -x 3, -x 0]

theorem point_injective : Function.Injective point := fun x y e => by
  have h (μ : Fin 4) : point x μ = point y μ := by rw [e]
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp [point] at h0 h1 h2 h3
  ext μ; fin_cases μ <;> simp [*]

/-- Complex points of the tube. -/
def toOldC (z : Fin 4 → ℂ) : Fin 4 → ℂ := ![z 3, -z 0, -z 1, -z 2]

/-- A test function in the coordinates of the donors. -/
def pull (f : TargetReconstruction.Test) : GoT.Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ toOld.symm.toContinuousLinearEquiv f

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def oldOps (o : TargetReconstruction.Ops V) : LatticeDag.FieldNodes.Ops V := ⟨o.star, o.rot, o.finite, o.polynomial⟩

def oldPoints (G : TargetReconstruction.Points V) : LatticeDag.FieldNodes.Points V := fun k x => G k fun j => point (x j)

/-- The functional is the integral of the function. -/
def oldValue (G : TargetReconstruction.Points V) : Schwinger V := fun k v f => ∫ x : Fin k → E4, oldPoints G k x v * ∏ j, f j (x j)

/-! ## The theory of the donors -/

section theory
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The theory of the donors with labels in `V`. The parts that do not occur here are zero. -/
@[reducible] def plain (o : TargetReconstruction.Ops V) (U : PoincareRep H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth) :
    GoT.Theory where
  H := H
  U := U
  Ω := Ω
  L := V
  dim := fun _ => ⊤
  field := φ
  der := 0
  star := o.star
  rot := o.rot
  δ := 0
  δb := 0
  Q := 0
  Qb := 0
  a := 0
  r := 0
  rb := 0
  φ := 0
  φb := 0
  R := 0
  J := 0
  Jb := 0
  Θ := 0

/-- What the donors prove about a theory. -/
structure Old (o : TargetReconstruction.Ops V) (U : PoincareRep H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
    (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ) : Prop where
  fields : Fields (plain o U Ω φ)
  spectrum : U.SpectrumIn forwardCone
  vacuum_lor : ∀ A, U.lor A Ω = Ω
  covariant : ∀ v (A A' : SL2) (h h' : GoT.Test), A'.1 = A.1.map conj → (∀ x, h' (GoT.lorentz A x) = h x) → ∀ ψ : U.smooth,
    U.lor A (φ v h ψ) = (φ (o.rot (A, A') v) h' ⟨U.lor A ψ, PoincareRep.lor_mem ψ.2 A⟩ : H)
  even : ∀ v w (f g : GoT.Test), Spacelike f g → o.par v = v → φ v f * φ w g = φ w g * φ v f
  odd : ∀ v w (f g : GoT.Test), Spacelike f g → o.par v = -v → o.par w = -w → φ v f * φ w g = -(φ w g * φ v f)
  continues : ∀ k v, LatticeGap.Continues (plain o U Ω φ) v (W k v)
  total : LocalCore.Total U (plain o U Ω φ).localVectors

/-- The same theory in the types of `Paper.Target`. -/
def new (U : PoincareRep H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
    (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ) : TargetReconstruction.Theory V where
  H := H
  vacuum := Ω
  domain := U.smooth
  field v f := φ v (pull f)
  poincare a A := (U.lor A).trans (U.trans (toOld a))
  continued v z := W _ v fun j => toOldC (z j)

end theory

/-! ## Nodes -/

/-- The clauses of `Euclidean` are the axioms of the donors in other coordinates. -/
def ToAxioms : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : TargetReconstruction.Ops V) (G : TargetReconstruction.Points V), Euclidean o G →
    Axioms (oldValue G) (oldPoints G) (oldOps o)

/-- `P` holds for all theories that the donors give. -/
def ForOld (P : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (_ : TargetReconstruction.Ops V) (_ : TargetReconstruction.Theory V), Prop) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : TargetReconstruction.Ops V) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth) (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ),
    Old o U Ω φ W → P o (new U Ω φ W)

/-- The clauses of `Wightman` about the Poincaré group and the vacuum. -/
structure PoincarePart (T : TargetReconstruction.Theory V) : Prop where
  vacuum_unit : ‖T.vacuum‖ = 1
  vacuum_mem : T.vacuum ∈ T.domain
  poincare_one : T.poincare 0 1 = .refl ℂ T.H
  poincare_mul : ∀ (a b : Space) A B,
    T.poincare (a + WithLp.toLp 2 (Paper.lorentz A *ᵥ b.ofLp)) (A*B) = (T.poincare b B).trans (T.poincare a A)
  poincare_continuous : ∀ ψ, Continuous fun p : Space × TargetReconstruction.SL2 => T.poincare p.1 p.2 ψ
  poincare_domain : ∀ a A, ∀ ψ ∈ T.domain, T.poincare a A ψ ∈ T.domain
  momentum_domain : ∀ μ, ∀ ψ ∈ T.domain, DifferentiableAt ℝ (fun t : ℝ => T.poincare (t • EuclideanSpace.single μ 1) 1 ψ) 0
  vacuum_invariant : ∀ a A, T.poincare a A T.vacuum = T.vacuum

/-- The clauses of `Wightman` about single fields and pairs of fields. -/
structure FieldPart (o : TargetReconstruction.Ops V) (T : TargetReconstruction.Theory V) : Prop where
  linear : ∀ v (z : ℂ) f g ψ, T.field v (z • f + g) ψ = z • T.field v f ψ + T.field v g ψ
  linear_label : ∀ (z : ℂ) v w f ψ, T.field (z • v + w) f ψ = z • T.field v f ψ + T.field w f ψ
  tempered : ∀ v (ψ χ : T.domain), Continuous fun f => ⟪(ψ:T.H), T.field v f χ⟫_ℂ
  adjoint : ∀ v f g (ψ χ : T.domain), (∀ x, g x = conj (f x)) →
    ⟪(T.field v f ψ : T.H), χ⟫_ℂ = ⟪(ψ:T.H), T.field (o.star v) g χ⟫_ℂ
  covariant : ∀ a A B v f g (ψ χ : T.domain), IsConj A B →
    (∀ x : Space, g (a + WithLp.toLp 2 (Paper.lorentz A *ᵥ x.ofLp)) = f x) → T.poincare a A ψ = χ →
    T.poincare a A (T.field v f ψ) = T.field (o.rot (A,B) v) g χ
  local_even : ∀ v w (f g : TargetReconstruction.Test), (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) →
    o.par v = v → ∀ ψ, T.field v f (T.field w g ψ) = T.field w g (T.field v f ψ)
  local_odd : ∀ v w (f g : TargetReconstruction.Test), (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) →
    o.par v = -v → o.par w = -w → ∀ ψ, T.field v f (T.field w g ψ) = -T.field w g (T.field v f ψ)

/-- The spectrum condition for functions with support away from the cone gives the one for functions that vanish on the cone. -/
def ClosedCone : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn GoT.forwardCone →
    ForwardCone fun a : Space => U.trans (toOld a)

/-- The function in the tube does not change under a common complex translation. -/
def TubeShift : Prop :=
  ∀ T : GoT.Theory, Fields T → T.U.SpectrumIn GoT.forwardCone → ∀ (k : ℕ) (v : Fin k → T.L) F, LatticeGap.Continues T v F →
    ∀ z ∈ LatticeGap.tube k, ∀ a : Fin 4 → ℂ, F (fun j => z j + a) = F z

/-- The boundary values exist for all test functions, not only for compact supports. -/
def FullBoundary : Prop :=
  ∀ T : GoT.Theory, Fields T → T.U.SpectrumIn GoT.forwardCone → ∀ (k : ℕ) (v : Fin k → T.L) F, LatticeGap.Continues T v F →
    ∀ h : Fin k → GoT.Test,
      (∀ ε > 0, Integrable fun x : Fin k → E4 => F (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) * ∏ j, h j (x j)) ∧
      Tendsto (fun ε : ℝ => ∫ x : Fin k → E4, F (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) * ∏ j, h j (x j))
        (𝓝[>] 0) (𝓝 ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (v j) (h j)).prod T.Ω : T.H)⟫_ℂ)

/-- The clauses of `Wightman` about the functions in the tube. -/
structure TubePart (T : TargetReconstruction.Theory V) : Prop where
  analytic : ∀ {k} (v : Fin k → V), DifferentiableOn ℂ (T.continued v) (Paper.tube k)
  boundary : ∀ {k} (v : Fin k → V) (h : Fin k → TargetReconstruction.Test) (m : T.vacuum ∈ T.domain),
    (∀ ε > 0, Integrable fun x : Fin k → Space => (∏ j, h j (x j)) * T.continued v (shifted ε x)) ∧
    Tendsto (fun ε => ∫ x : Fin k → Space, (∏ j, h j (x j)) * T.continued v (shifted ε x)) (𝓝[>] 0)
      (𝓝 ⟪T.vacuum, T.word (List.ofFn fun j => (v j,h j)) ⟨T.vacuum,m⟩⟫_ℂ)

/-- Change of coordinates for the functions in the tube. -/
def TubeCoordinates : Prop := TubeShift → FullBoundary → ForOld fun _ T => TubePart T

def PoincareCoordinates : Prop := ForOld fun _ T => PoincarePart T

def FieldCoordinates : Prop := ForOld fun o T => FieldPart o T

/-- The words of fields create a dense set from the vacuum. -/
def CyclicCoordinates : Prop :=
  ForOld fun _ T => ∀ m : T.vacuum ∈ T.domain, Dense (Submodule.span ℂ {ψ : T.H | ∃ w, ψ = T.word w ⟨T.vacuum,m⟩} : Set T.H)

def RegularCoordinates : Prop := ForOld fun _ T => Regular T

/-- At Euclidean points in decreasing order the function of the donors at the other coordinates is `G`. -/
def EuclideanCoordinates : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (G : TargetReconstruction.Points V) (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ),
    (∀ k v (x : Fin k → E4), (∀ i j, i < j → x i 0 < x j 0) → W k v (euclid x) = oldPoints G k x v) →
    ∀ k v (y : Fin k → Space), (∀ i j, i < j → y j 3 < y i 3) → W k v (fun j => toOldC (euclidean y j)) = G k y v

end
end TargetReconstruction.Donor
