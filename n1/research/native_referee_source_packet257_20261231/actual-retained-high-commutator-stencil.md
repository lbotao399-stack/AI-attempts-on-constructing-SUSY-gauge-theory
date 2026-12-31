# Concrete actual high retained measured birth: [F01,F23]·X, weight 11/2

31 December 07:55 UTC. Source-only, no native replay. Same original occupied physics and common selected W. The target literal low fields and renormalization matrix are not modified; this is a high auxiliary retained field required by Generation all-J.

## 1. Exact physical stencil and centered coordinate

Original Fields, blob from 426348fd, (1)–(5), and Birth blob170603305e81144c98941902622042c53fb9ad61 §§1–2. Choose τ=(r1=r2=0;l1=0), w=2+2+3/2=11/2. At retained t<N and root o let
    A(o) = [F_{01}(o),F_{23}(o)],
    H_α(o) = 1_good · (h t_t²)^(-1) Σ_c A_c(o) X_α^c(o).
The four signed leaves clover is exactly original Fields §1 proof, not literal target forward one-face. (F_{mu
u}=rac18sum_{epsilon,epsilon'=pm1}epsilonepsilon'(U_{epsilon,epsilon'}-U_{epsilon,epsilon'}^{-1})). The old basis is (T_c=-iσ_c/2) (original Insertions §1 blob580320f6fd4bbbce6466c0472710532b7ed59b82), with ([T_a,T_b]=epsilon_{abc}T_c); thus (A_c = ReTr(iσ_c A)), equal to −2 times native i-Pauli `colorCoeff`. This conversion is necessary: do not use the native i-Pauli component as if it were the old T component. The original t_t stencil unit is a derivative unit, not the bare coupling.

H is odd and homogeneous in one centered X. It is nonzero in the free jet space V11/2 before equations: take B1 constant closed curvature with only 01 component T0, B2 only 23 component T1; take ξ constant with α color T2. The mixed second derivative of the clover commutator is T2, the t_t² factor cancels exactly, the h from (3) cancels h^-1, giving 1. There is no factor 2: each ordered plane is nonzero on only one of B1,B2; crossed derivative vanishes. Consequently P_{11/2} H on this jet is 1 at flat. Lower readings vanish exactly by the original sign argument: at identity both clovers zero, two curvature derivatives are necessary; only one spin slot is present, so minimal weight is 11/2. Held good indicator equals1 in a neighborhood of the flat origin including infinitesimal marked links, not differentiated. This does NOT assert nonzero in the interacting equation quotient or that this chosen high class gives an independent continuum label.

Gauge invariance: both plaquette-rooted clovers are conjugated by g(o), their commutator likewise; adjoint action preserves real color pairing with the centered X. Its stored support is the union of eight four-link rooted leaves, plus root spin slot and the original incident tests. No off-root spinor path is used in this example. The same t<N centered X is the actual measurement from Birth §1: microscopic spin row is B_t at that history and the explicitly incident equation/fine contacts have been subtracted before evaluation. On the t-level incoming ket it is therefore exactly the centered CAR X, raw first-list generator. Do not apply B_t again as a second transfer factor in the t-level exterior polynomial. Its complete root good test must include dependent predictor/repair and instruction windows, as in Birth §1; a clipped no-test coefficient is not the actual measured field.

## 2. Concrete native local expression (source, not replay)

Use Step17Source.Occupied.HardTwo.readGauge in ActualHardTwoOrientedRowPath432 and Paper.ActualAuthorGeneratedExteriorRead432.Slot, OutExt, slotEquiv. Gauge field V is the ACTUAL retained same-site field on lattice s, not a fresh field used for averaging; initial hard2 fiber is already below birth. The original Paper.Component N constructor is (x,α,c). The following direct source avoids authorMap/actualWholeRawCentered entirely:

```lean
import ActualHardTwoOrientedRowPath432
import ActualAuthorGeneratedExteriorRead432
import ActualThreeListBranchPathAllOutput432

noncomputable section
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
open Step17Source.Occupied.HardTwo
open XuGap.ActualWickOrderedRecords851
open scoped BigOperators Matrix

variable {N : ℕ+}

def retainedStep (j : Fin 4) (b : Bool) : Paper.Lattice N :=
  if b then Paper.unitStep j else -Paper.unitStep j

def retainedEdgeRead (x : Paper.Lattice N) (j : Fin 4) (b : Bool) :
    (Paper.Lattice N × Fin 4) × Bool :=
  ((if b then x else x - Paper.unitStep j, j), b)

def retainedSignedLeaf (o : Paper.Lattice N) (μ ν : Fin 4)
    (b c : Bool) : List ((Paper.Lattice N × Fin 4) × Bool) :=
  let x := o + retainedStep μ b
  let y := x + retainedStep ν c
  let z := o + retainedStep ν c
  [retainedEdgeRead o μ b, retainedEdgeRead x ν c,
   retainedEdgeRead y μ (!b), retainedEdgeRead z ν (!c)]

def retainedSign (b : Bool) : ℂ := if b then 1 else -1

def retainedLeafValue (V : Paper.GaugeField N) (o : Paper.Lattice N)
    (μ ν : Fin 4) (b c : Bool) : Paper.SU2 :=
  ((retainedSignedLeaf o μ ν b c).map (readGauge V)).prod

def retainedOldClover (V : Paper.GaugeField N) (o : Paper.Lattice N)
    (μ ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/8 : ℂ) • ∑ b : Bool, ∑ c : Bool,
    let u := retainedLeafValue V o μ ν b c
    (retainedSign b * retainedSign c) • (u.val - (u⁻¹).val)

def retainedOldColor (F : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) : ℝ :=
  (Matrix.trace ((Complex.I • Paper.pauli a) * F)).re

def retainedCenteredLetter (o : Paper.Lattice N) (α : Fin 4) (a : Fin 3) :
    OutExt N :=
  ExteriorAlgebra.ι ℂ (signedBasis (Slot N) (slotEquiv N (o,α,a)))

def retainedHighCoefficient (V : Paper.GaugeField N) (o : Paper.Lattice N)
    (a : Fin 3) : ℝ :=
  let A := retainedOldClover V o 0 1
  let B := retainedOldClover V o 2 3
  retainedOldColor (A*B-B*A) a

def retainedHighMarkedStencil (V : Paper.GaugeField N) (o : Paper.Lattice N)
    (α : Fin 4) (h t : ℝ) (good : Prop) [Decidable good] : OutExt N :=
  if good then ∑ a : Fin 3,
    ((retainedHighCoefficient V o a : ℂ) / ((h : ℂ)*(t : ℂ)^2)) •
      retainedCenteredLetter o α a
  else 0

-- Exact no-live field, not a hypothetical arbitrary output.
theorem retainedHighMarkedStencil_bad (V : Paper.GaugeField N)
    (o : Paper.Lattice N) (α : Fin 4) (h t : ℝ)
    (good : Prop) [Decidable good] (hg : ¬ good) :
    retainedHighMarkedStencil V o α h t good = 0 := by
  simp [retainedHighMarkedStencil, hg]
```

The name Paper.unitStep is used as in the pinned Wilson rows; actual code syntax may require (N:=N), and SU2 is the pinned Paper alias. No claim of elaboration. Pure raw exact coefficient on singleton `{slotEquiv N (o,α,c)}` is v_c, all other slot subsets zero. This follows existing actualCanonicalCoefficient for one sorted key and coefficient linearity; no arbitrary chosen hbase. The physical source contribution for unit test f at root o multiplies each v_c by the exact birth test/profile and own renormalization coefficient. No artificial scale lift.

## 3. One actual high odd response on an arbitrary selected component

Register H as a new raw regular exponent key of actual numbered E component (§8a previous note), marker singleton {i}. Its canonical exterior field is the above actual finite sum on the held V. At a selected chart z, v_c = good(z) f(o) A_c(V(z))/(h t²), and `k_c=slotEquiv N (o,α,c)`. With no other newly measured raw source, and one actual canonical old/comparison branch w, use genuine unprojected raw open row `L_c=T e_{k_c}`, actual ordered raw-to-old/comparison pair coefficient c_{c,a}, formal occurrence-key antiderivation δ_c before T. The one-mark physical coefficient is
    S exp(D) Σ_{c=0}² v_c [ L_c · T W(w) + T δ_c W(w) ].
This is the exact finite response from the first mate recurrence in original Determinant (6)–(7). No output contraction after T. S is the single actual scalar for this branch/chart and D the genuine compatible stationary graph (not flat graph zero). If w is empty, this reduces to S exp(D) Σ v_c L_c; even with no explicit collision, degree3 includes D times that open row. For an actual nonempty w the contraction term is necessary. The raw key is before all inherited and comparison keys, so no ambiguity about pair ordering. Source marker singleton has ε1=+1; mixed odd labels use the exact external signed union before field-order extraction. Use one common selected union of all eight leaf reads, old/comparison and path dependencies, including actual Q/mean/instruction data and masks; integrate the physical response there once with the actual local Gaussian, ratios and scalar. This is a concrete high one-mark source, not the full fitted high T_s column after all connected/restore sums.

A bound at this fixed finite component follows actual all-output path cap: raw exterior radius r_in times Σ|v_c| (only degree1). Since unitary clover has op norm ≤1 and commutator ≤2, finite color extraction |Tr(iσ A)|≤2||A||, giving crude Σ|v_c|≤12 |f(o)|/(h t²) on good, zero on false. On actual good neighborhood original Fields/stencil bound uses clover O(t), replacing crude t^-2 loss by O(1), with uniform fixed-order derivative estimates in scaled coordinates from the exact eight length-four signed path jets. Use actualPathJetPrice, product Leibniz and sign sum; derivative direction support union of stored leaf links and actual held test masks. No derivative of good. Bound doesn't on its own pay hCost, old cofactor or full normalized principal transfer. For all-J generation need the same construction for all fixed types (r_i,l_j) with symmetrized covariant differences and actual finite bank, plus full quantitative chronological regular/exceptional integration. This example witnesses actual raw high producer placement; no score/native closure.

## 4. Actual selected derivative cap for the concrete raw coefficient

Original Insertions §2 literal: “Put the good test on the stencil and its incident faces. Each column has norm bounded by a fixed constant, also for the six derivatives, since on this domain F_p and its tested positive derivatives cost C t_s.” For the two-clover high example one can show arbitrary fixed positive derivative cost directly (assuming original fixed-order tested link direction and actual good threshold, not a statement about differentiating the indicator). Let 0<t≤1. Each of four leaves and each inverse leaf is a length-four unitary route. On the actual good neighborhood its chord is ≤C_g t, hence the four-leaf sum has norm ≤C_g t. For j≥1 in one actual left-exponential direction with every generator norm ≤t, existing native actualPathJetPrice gives ≤(4t)^j per signed path for its jth derivative, with inverse path the reversed four signed reads. Thus `||D^j F|| ≤ 4^j t` for j≥1 (the 1/8 factor cancels the eight terms). For mixed unit tested coordinate directions, product differentiation assigns each of j distinct derivative occurrences to one of four path slots; at most 4^j terms of norm ≤t^j, exactly the same bound. Multiple derivatives on one exponential at base use its symmetrized product, operator norm ≤product of norms. No loss in path length or multiplicity. Put C=max(C_g,1). By commutator product rule, every mixed jth derivative of A=[F01,F23] costs ≤2 C² 8^j t²: distribute its j directions between factors, each term bounded by 2C²4^j t², at most 2^j terms. Therefore h t² normalization produces h^-1×2C²8^j, no t^-2 loss; one-slot h weight cancels h^-1. Color extraction ≤2||A|| for each of three colors yields the explicit raw bank cap
    h Σ_c |D^j v_c| ≤ 12 C² 8^j |f(o)|
at fixed good held selection (profile factor independent of tested link). Off the chosen good predicate all terms exactly zero. This pays the fixed raw stencil derivative and slot radius cost on actual support, not the derivative of a moving boundary, nor the old cohort/corrector/graph/concentration expenses. The good test and its negative/repair neighborhoods remain actual marked support and price. This binds the one concrete high measured coefficient to the existing actual all-target path cap at radius h r: its measured raw factor ≤12 C²8^j |f(o)| r. The bare no-indicator stencil needs a separate compulsory bad flag energy reserve and is NOT used here.
