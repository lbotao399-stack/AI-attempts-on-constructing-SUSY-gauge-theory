import SectorGap.ChargeKernel
import SectorGap.ClosedAlgebra

/-!
# The charge representation in the original variables

The statement Reconstructed mentions only the physical theory T, its
operators and Hilbert space. No chart, auxiliary domain, gap estimate
or choice of translation resolution occurs in the conclusion.
-/

noncomputable section
open GoT GoT.Ward XuGap
open scoped InnerProductSpace LinearPMap ComplexConjugate
namespace SectorGap.Charges

def spinQ (T : Theory) (i : Fin 2) : T.U.smooth →ₗ[ℂ] T.H :=
  ((√(2 / T.a) : ℝ) : ℂ) • ∑ j, GoT.eps i j • T.U.smooth.subtype.comp (T.Qb j)

def spinBar (T : Theory) (i : Fin 2) : T.U.smooth →ₗ[ℂ] T.H :=
  -((√(2 / T.a) : ℝ) : ℂ) • ∑ j, GoT.eps i j • T.U.smooth.subtype.comp (T.Q j)

def realOp (T : Theory) (i : Fin 2) (z : ℂ) : T.H →ₗ.[ℂ] T.H :=
  ⟨T.U.smooth,z • spinQ T i + conj z • spinBar T i⟩

def OnGraph (T : Theory) (x : T.H) (y : FourValues T.H) : Prop :=
  ∀ i b, ∃ h : x ∈ (realOp T i (phase b))†.domain,
    (realOp T i (phase b))† ⟨x,h⟩ = y i b

def Products (T : Theory) (x : T.H) (y : FourValues T.H)
    (z : FourValues (FourValues T.H)) : Prop :=
  OnGraph T x y ∧ ∀ i b, OnGraph T (y i b) (z i b)

structure Reconstructed (T : Theory) : Prop where
  direction : ∀ i z, Essential (realOp T i z)
  translation : ∀ j, Essential (original T j)
  kernel : ∀ x, OnGraph T x 0 ↔ x = ⟪(T.Ω : T.H),x⟫_ℂ • (T.Ω : T.H)
  vacuum : OnGraph T T.Ω 0
  domain : ∀ x, (∃ y z, Products T x y z) ↔ x ∈ (original T 0)†.domain
  all : ∀ x y z, Products T x y z →
    ∃ p : Fin 4 → T.H, (∀ j, ∃ h : x ∈ (original T j)†.domain,
      (original T j)† ⟨x,h⟩ = p j) ∧ Mixed z p ∧ squares z = 64 * ‖p 0‖^2

variable {T : Theory} (A : Continuum T)

theorem charge_eq (i : Fin 2) (z : ℂ) :
    op A.M.Z.fields.susy i z = realOp T i z := by
  apply LinearPMap.ext A.M.smooth
  intro x hx hy
  let v : A.M.J.resolution.smooth := ⟨x,hx⟩
  let u : T.U.smooth := ⟨x,hy⟩
  change (axis A.M.Z.fields.susy i z v : T.H) = (z • spinQ T i + conj z • spinBar T i) u
  simp only [axis,LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,
    A.M.Q i v u rfl,A.M.bar i v u rfl,spinQ,spinBar,LinearMap.sum_apply,LinearMap.comp_apply,
    Submodule.subtype_apply]

theorem same_graph (x : T.H) (y : FourValues T.H) : Graph A.M.Z x y ↔ OnGraph T x y := by
  have eq : op A.M.Z.fields.susy = realOp T := funext fun i => funext (charge_eq A i)
  unfold Graph OnGraph
  rw [eq]

theorem same_products (x : T.H) (y : FourValues T.H) (z : FourValues (FourValues T.H)) :
    Twice A.M.Z x y z ↔ Products T x y z := by
  simp only [Products,← same_graph A]
  exact ⟨fun a => ⟨a.first,a.next⟩,fun a => ⟨a.1,a.2⟩⟩

include A
theorem original_kernel (x : T.H) : OnGraph T x 0 ↔ x = ⟪(T.Ω : T.H),x⟫_ℂ • (T.Ω : T.H) := by
  rw [← same_graph A,no_gap_kernel,A.M.vacuum]

theorem original_vacuum : OnGraph T T.Ω 0 := by
  rw [← same_graph A,← A.M.vacuum]
  have h := core A.M.Z A.M.Z.fields.vacuum
  simpa only [vacuum,Submodule.coe_zero,Pi.zero_def] using h

theorem physical : Reconstructed T := by
  have c := closed A
  refine ⟨fun i z => ?_,c.self,original_kernel A,original_vacuum A,fun x => ?_,?_⟩
  · rw [← charge_eq A]
    exact essential A.M.Z i z
  · simp only [← same_products A]
    exact c.domain x
  · intro x y z g
    exact c.all x y z ((same_products A x y z).mpr g)

omit A in
theorem reconstructed (h : SYM T) : Reconstructed T := by
  obtain ⟨A⟩ := continuum h
  exact physical A

end SectorGap.Charges

#print axioms SectorGap.Charges.charge_eq
#print axioms SectorGap.Charges.same_graph
#print axioms SectorGap.Charges.same_products
#print axioms SectorGap.Charges.original_kernel
#print axioms SectorGap.Charges.original_vacuum
#print axioms SectorGap.Charges.physical
#print axioms SectorGap.Charges.reconstructed
