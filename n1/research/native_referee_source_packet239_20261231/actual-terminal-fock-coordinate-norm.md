# Actual terminal exterior coefficient norm from existing original U02 CAR

This binds the actual `Evaluated` action norm in FilledAction to the literal original physical coefficient space, rather than an abstract normed group. Exact source at d21cc872e…: `mass_gap_u02_occupied_20261228/FockForm.lean` defines fockForm on original centered source dual Ket, proves conjugate symmetry, positive definite, unit reference and reference bra W↦W 1. `FockOperators.lean` proves slotX/slotY mutual adjoints with conjugated row; `SourceCAR.lean` proves slotXY=dotProduct and slotXX/YY=0. These are exact original actual microscopic centered modes, not generic free reference. `ParticleAdjoint.lean` proves actual create/destroy mutual adjoints too. `OriginalCanonicalRGSource851.lean` (historical packet n1/research/mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/B1-supp/historical/XuGap) proves exact rectangular canonical transport and contact pullback in the same dual-exterior coordinates. The original terminal E_H evaluates output particle/hole modes with covariance projection and common actual graph at held links; the specific P_H and 1−P_H projected rows must still be bound by actual route certificates. No abstract physical Hilbert assumption required for *terminal norm* itself.

## 1. Construct actual NormedAddCommGroup as finite positive form
Mathlib pinned local `Analysis/InnerProductSpace/Defs.lean` lines137–154 exact `InnerProductSpace.Core` fields inner, conj_inner_symm, re_inner_nonneg, add_left, smul_left, definite; line470 `Core.toNormedAddCommGroup` gives norm sqrt(re inner), local Core instance. Thus `E=Ket(Slot n)` with its genuine coefficient norm is available without a surjective basis theorem or arbitrary chosen Euclidean norm. FockForm is linear in second argument by construction; first add/conj_smul from fock_conj. Positive semidef from form_nonnegative, definite by fock_positive. State explicit local instance in this module only so other Ket instances aren't silently replaced. Raw native source candidate (full dependency replay not claimed):
```lean
import XuGap.SourceCAR
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
namespace XuGap.OriginalMeasure.Occupied
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix BigOperators
noncomputable section
variable {n:ℕ} [NeZero n]

def actualFockCore : InnerProductSpace.Core ℂ (Ket (Slot n)) where
  inner F G := fockForm F G
  conj_inner_symm F G := fock_conj G F
  re_inner_nonneg F := by
    rw [fock_coefficients]
    exact form_nonnegative _ _ _
  add_left F G H := by
    rw [←fock_conj H,map_add,fock_conj,fock_conj] -- map_add of fixed H's linear form
  smul_left F G c := by
    rw [←fock_conj G,map_smul,map_mul,fock_conj]
    rfl
  definite F h := by
    by_contra hn
    have hp:=fock_positive hn
    rw [h] at hp
    exact (lt_irrefl 0) hp

local instance : InnerProductSpace.Core ℂ (Ket (Slot n)) := actualFockCore
local instance : NormedAddCommGroup (Ket (Slot n)) :=
  InnerProductSpace.Core.toNormedAddCommGroup

theorem actualFock_norm (F:Ket (Slot n)) : ‖F‖=Real.sqrt (fockForm F F).re := rfl

theorem actualFock_norm_sq (F:Ket (Slot n)) : ‖F‖^2=(fockForm F F).re := by
  rw [actualFock_norm,Real.sq_sqrt]
  rw [fock_coefficients]
  exact form_nonnegative _ _ _

theorem actualFock_reference_norm (e:Even n) : ‖reference n‖=1 := by
  rw [actualFock_norm,reference_unit e]
  norm_num

/-- Empty bra is bounded by coefficient norm, directly from
first branch of all-subwords coefficient square sum. -/
theorem form_normSq_le (F:Ket (Slot n)) (l:List (Slot n)) (a:Bra (Slot n)) :
    Complex.normSq (F a) ≤ (formAt F F l a).re := by
  induction l generalizing a with
  | nil => rw [form_empty,Complex.ofReal_re]
  | cons i l ih =>
    rw [formAt,Complex.add_re]
    exact (ih a).trans (le_add_of_nonneg_right (form_nonnegative F l _))

theorem actualFock_bra_bound (e:Even n) (F:Ket (Slot n)) :
    ‖fockForm (reference n) F‖≤‖F‖ := by
  rw [reference_bra e,actualFock_norm]
  have h:=form_normSq_le (chart n F) (physicalList n) 1
  rw [chart_empty,←fock_coefficients] at h
  have hF : 0≤(fockForm F F).re := by rw [fock_coefficients]; exact form_nonnegative _ _ _
  rw [←Real.sqrt_le_sqrt_iff (Complex.normSq_nonneg _) hF] at h
  exact (by simpa [Complex.sqrt_normSq_eq_norm] using h)

end
end XuGap.OriginalMeasure.Occupied
```
Syntax notes: `fock_conj` rewrite under lhs requires explicit `calc` if ambiguous; `smul_left` may need extracting `smul_eq_mul`; `Complex.sqrt_normSq_eq_norm` actual API verify (or use Complex.normSq_eq_norm_sq, Real.sqrt_sq_eq_abs). Core is class marked local; local NormedAddCommGroup should be unique. The actual source form proof gives norm group directly. No need NormedSpace for FilledAction because it uses only normed-group property.

## 2. Exact actual slot action upper bound from existing CAR
For W in actual physical Fock form, X=slotX n f, Y=slotY n (conjugated f). The already native adjoints give
 Fock(XW,XW)+Fock(YW,YW)=Fock(W,(YX+XY)W)
 = (conjugated f ⬝ᵥ f)·Fock(W,W).
Each square real nonnegative. Real norm dot row Σ‖f i‖². Thus both operator-action norms ≤||f||₂·||W||_actual. This is the literal unit site column/read that first boxes uses, not a norm assigned posthoc. Projected vectors (P_H or 1−P_H) are contractions when actual genuine reference projection Hermitian idempotent (old repaired state, not arbitrary cap extension off physical test). Their Euclidean row norm≤1 for a unit site slot. Source's weighted slot product then dominates arbitrary finite ordered monomial operator norm by repeated use; linear combination cost sum absolute coefficient × slot products, scalar action cost |c|. Terminal finite output records E_H act via these actual maps (plus sign/phase), establishing `Evaluated.estimate`'s actual action bound. Off-cap extended matrices during intermediate separated tests still require original individual norm estimates; do not assume they're projections there.

Raw candidate scalar squared identity:
```lean
theorem actualFock_slot_sum (f:Test (Slot n)) (W:Ket (Slot n)) :
    fockForm (slotX n f W) (slotX n f W) +
      fockForm (slotY n (conjugated f) W) (slotY n (conjugated f) W) =
        (conjugated f ⬝ᵥ f)*fockForm W W := by
  rw [slotX_adjoint,slotY_adjoint,conjugated_twice,←map_add]
  have h := congrArg (fun T:Mode (Slot n)=>T W) (slotXY f (conjugated f))
  simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,
    Module.End.one_apply] at h
  rw [add_comm (slotY n (conjugated f) (slotX n f W)),h,map_smul,smul_eq_mul]

-- Take real parts, use actualFock_norm_sq and fock_real,
-- and sum of norm squares of row components for dot product.
-- Each term bounded by RHS, square root gives actual slot operator norm.
```
For particle/hole terminal projected modes, original notes use the occupied projection H with the canonical excitation convention; existing actual `create,destroy` are original full particle columns and satisfy actual anticommutator `take_give`. Apply the identical argument to these and actual projected rows, but explicitly identify H-particle/hole row map from regions/Integrand source before claiming equality. B1 owns actual route/record and projected row costs; I supply exact terminal Fock norm and raw/centered bra read. This is source-only, still need native actual all-history coefficient identity and terminal roster.

## 3. Exact terminal E_H projection/row dictionary now pinned
Original rotation note §4 (fetch at d21cc872e) literally: for projection P, E_P sends a particle to a†((1−P)e_i) and a hole to a(P e_i), in source word order. Regions blob12b8fbc… §2 confirms terminal open creation in ker H, open removal argument in ran H. Original words blob72170af… (1)–(3) gives actual plus reference, full original creator/remover column and Φ linear unitary to coefficient Hilbert, massless bare Berezin read with i^k. Native ParticleColumns defines actual create/destroy as returns from centered chart, and ParticleMoves gives take_give, take_swap, give_swap; ParticleAdjoint gives their mutual adjoints including conjugated rows.

In the explicit linear-coordinate convention of native `create n f`, `destroy n f`, define 
`particleRow H i j=(1-H) j i` and `holeRow H i j=conj (H j i)`.
The latter conjugates the physical column because annihilation of a vector is anti-linear with respect to its vector argument, while native f is linear coefficient row. Then for Hermitian idempotent actual H,
\[
\sum_j\mathrm{particleRow}(H,i,j)\mathrm{holeRow}(H,k,j)=
[H^\dagger(1-H)]_{ki}=0.
\]
Same-type anticommute by actual CAR. Thus all output E_H generators pairwise graded-anticommute, with zero cross contraction. This justifies unmarked even factors commuting with terminal selected marked source factors. Row norms squared are respectively Re(1−H)_{ii}, Re H_{ii}; they sum to1 and are nonnegative, hence each ≤1. Proof is diagonal of projection identities H†H=H, (1−H)†(1−H)=1−H; applies actual genuine held repair projection, not arbitrary extended cap matrices. Consequently native create/destroy uniform CAR norm gives each E_H unit slot map norm≤1; h-weighted monomial cost≥product actual row norms, as used in old first boxes. Scalar phase and graph/reference unmarked factors have separate norm cost from original compensated ket. No additional source phase selected. The orthogonality and bound use only literal matrix equalities, not free approximations or positivity of gauge measure.

Raw small matrix/actual CAR candidate supplement (uncompiled):
```lean
import XuGap.ParticleMoves
-- plus actualFockCore source above
namespace XuGap.OriginalMeasure.Occupied
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
variable {n:ℕ} [NeZero n]

def terminalParticleRow (H:Op n) (i:Slot n) : Test (Slot n) :=
  fun j=> (1-H) j i

def terminalHoleRow (H:Op n) (i:Slot n) : Test (Slot n) :=
  fun j=>conj (H j i)

theorem terminal_cross_zero (H:Op n) (hH:Hᴴ=H) (hP:H*H=H)
    (i k:Slot n) : terminalParticleRow H i ⬝ᵥ terminalHoleRow H k=0 := by
  have h : Hᴴ*(1-H)=0 := by rw [hH,mul_sub,mul_one,hP,sub_self]
  have hh:=congrArg (fun A:Op n=>A k i) h
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.zero_apply] at hh
  unfold terminalParticleRow terminalHoleRow dotProduct
  simpa only [mul_comm] using hh

theorem terminal_cross_action_zero (H:Op n) (hH:Hᴴ=H) (hP:H*H=H)
    (i k:Slot n) (W:Ket (Slot n)) :
    destroy n (terminalHoleRow H k) (create n (terminalParticleRow H i) W)=
      -create n (terminalParticleRow H i) (destroy n (terminalHoleRow H k) W) := by
  rw [take_give,terminal_cross_zero H hH hP i k,zero_smul,zero_sub]

theorem physical_particle_slot_squares (f:Test (Slot n)) (W:Ket (Slot n)) :
    fockForm (create n f W) (create n f W)+
      fockForm (destroy n (conjugated f) W) (destroy n (conjugated f) W)=
      (f ⬝ᵥ conjugated f)*fockForm W W := by
  rw [creation_adjoint,particle_adjoint,conjugated_twice,←map_add]
  rw [take_give,sub_add_cancel,map_smul,smul_eq_mul]

end
end XuGap.OriginalMeasure.Occupied
```
The final matrix row norm lemma and physical `actualFockCore` square norm transfer must still be registered. Existing Native `take_give` proof makes this an exact actual particle norm identity. Full original chronological source carrier and terminal record equality still outstanding. No native replay claimed.
