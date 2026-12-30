# Step19: actual OS nonnegative selfadjoint Euclidean-time generator

Renko6626, native Dot, no Codex or remote writes, no score change.
This extends the very SAME physical bounded OS flow of accepted #2107
(exact adoption of #2091), not a new abstract Hilbert space or an assumed
operator-valued spectral theorem.

## Exact current source / scope

- Live author #1639 current head f47e06da7d664de3d56de25e3818814b3c7faccb
  (read 2026-12-30 18:05 UTC update), paper/main.tex blob
  860dfdac0be622c520ea61063cb178e7ee117427, Step19(a) Hilbert/vacuum/energy;
  (b) forward cone from the actual supersymmetry charge algebra; (c)
  Poincare via continued rotations. Same exact Paper.Target blob
  967fa99dc901bf0d66349b641fde1156cf62364c, paper/claims.json blob
  c27934668e88dfb6865b349741464a140c8d414c, Step19 Lean receipt null.
  Current native paper score 36.87/100; final target not proved.
- #2018 exact source pin bc16f7abbce8c20756d587156405f5a2a6a8928b,
  strict/actual-Step19-directional-linear-covariant-symmetric-domain-verified-Lean-dec30.md
  blob 03e93f3641741b711466647ebd5934c166f92f21; Step19TranslationDerivative
  blob e1914b241847728ba43b6205248297127819133a; Step19MomentumDomain blob
  f1261558c1178c4f8b2e23d6f666c57d6b349088; Step19MomentumClosable blob
  828b6def3d5bef7a8728e69a1fa80ecf850f8d69. They prove linearity,
  symmetry, domain density and closability of literal directional
  Minkowski momentum **assuming an actual QuantumTheory with IsWightman**.
  They do not construct the Euclidean generator from this OS flow.
  Independent mathematical Wightman reconstruction receipt blob
  4fc50afa173761cc57a28b55a0140b9d09d1074f explicitly uses positive OS H.
- Main pin 81802336ff39a567901c59a19f42c37f84209a6f:
  overlap_spectrum_condition_20261230 derives the cone from actual
  mixed-charge assumptions on a realized theory (Lean4.19).
  reconstruction_leaves_20261230 builds general reconstruction leaves
  and uses supplied fields, spectrum and Quantized data. Its spectral
  C(X) construction and WordSpace are not imports for this exact native
  Lean4.32 canonical Gram; no proof of this very unbounded generator
  was found there. No claims about their conditional theorem correctness
  beyond scope.
- Adopted #2107 original packet tree 03a2cf4512624b9571ad0db6f987c4902a4b70d7
  from e1e06627838b85e67d819b6d6e2f9fe128b87f83, main merge
  01a6a06991cdd06a54de250f7fea00e4fda47581. Exact matching local source
  files PhysicalCompactReconstruction, CanonicalOSFlow, CanonicalSourceFlow,
  ActualWordFlow, CanonicalCompletion. Original donor Kolmogorov kernel
  completion at 986dd35e0c0c930b90b0cd5886fb066ff7126be0 is reused.
  The adopted conditional physical source, correction/normalization,
  common translation law and bounded diagonal estimates stay explicit.

## Exact proof chain, no unbounded theorem assumed

Let F.E(t) denote the actual positive selfadjoint contraction semigroup
on the reconstructed S.H, and F.U(v) the actual transverse unitary
flow from CanonicalOSFlow. Strong continuity is vectorwise, not in
operator norm.

1. FlowAverage constructs bounded linear maps
      A x = integral_0^1 exp(-t) E(t)x dt,
      B = I - exp(-1) E(1).
   A is a **vector** Bochner interval integral, so no norm continuity of
   t -> E(t) is assumed. Linearity, norm <=1, actual time/space
   commutation, and selfadjointness follow by commuting bounded linear
   maps with the vector integral and using the given selfadjoint E(t).
   B is an actual unit in bounded-operator algebra because
   ||exp(-1) E(1)|| <= exp(-1)<1. This is elementary Neumann inversion,
   with no spectral measure assumption.
2. FlowDerivative proves the exact interval change
      E(s) A x = exp(s) integral_s^(s+1) exp(-t) E(t)x dt,
   for s>=0; the derivative on the right at s=0 is A x - B x, from
   genuine vector interval FTC and product rule. Negative real parameter
   in the auxiliary continuous integrand is clamped to time zero only
   for FTC and is never interpreted as a negative-time physical flow.
   A x=0 implies B x=0 by uniqueness of this strong right derivative,
   hence A injective. B's inverse supplies actual injectivity/surjectivity.
3. SelfAdjointGenerator constructs genuine Mathlib LinearPMap
      D(H) = ran A,  H(A x) = B x - A x.
   Since A is selfadjoint and injective, ran A is dense by the exact
   orthogonal-range/adjoint-kernel theorem. A and B commute, are
   selfadjoint, hence H is symmetric. (H+I)(A x)=B x is onto S.H.
   For z in the mathematical adjoint domain, choose x in D(H) with
   (H+I)x=(H*+I)z. The adjoint and symmetry identities make z-x
   orthogonal to ran(H+I)=S.H, so z=x and H*=H. This is the actual
   Mathlib adjoint equality, not just weak symmetry or closability.
   Selfadjointness gives closedness.
4. GeneratorDomain derives 0 <= Re <x,Hx> from the strong derivative
   of Re <x,E(s)x> at zero and contraction. The real inner product
   used for differentiation is the existing rclikeToReal of the same
   complex Hilbert, i.e. its real part. Conversely if any vector v has
   a strong right derivative z at zero, differentiate actual
   <v,E(t)x>=<E(t)v,x> against every x in D(H). This gives
   < -z,x>=<v,Hx>, so v is in the adjoint domain, hence in D(H) by
   H*=H, and H v=-z. Thus the domain is EXACTLY the strong right
   derivative domain, not an arbitrary smaller test domain. Fixed
   vectors have energy zero. Both actual time and actual transverse
   operators preserve D(H) and commute with H there, via their true
   commutation and the derivative characterization.
5. PhysicalGenerator.reconstructPhysicalCompactGenerator directly
   invokes the exact adopted reconstructPhysicalCompact with its same
   source hierarchy, joint Schwartz tensor, target label reflection,
   finite comparison, zero-point denominator, and translation inputs.
   Returns the same reconstructed positive Gram completion and actual
   bounded flow, with its actual nonnegative selfadjoint closed H,
   dense domain, normalized vacuum in D(H) of zero energy, and the
   same fixed vacuum for both translations. No additional generator
   input is required.

## Distinction from full Step19(a), (b), (c)

This proves the genuine positive unbounded Euclidean semigroup generator
and its strong derivative/domain/covariance on the actual reconstructed
Hilbert. It does NOT yet construct exp(i t H) as a strongly continuous
unitary real-time group, formalize spectral calculus exp(-tH)=E(t),
identify the eventual Minkowski target P0 or all its spatial momentum
generators on a common invariant field domain, or give joint spectrum/
forward cone, supersymmetry charges, boosts or Wightman fields. Those
need the subsequent spectral/charge/reconstruction interfaces and
actual source conditions. In particular RP alone does not imply the
forward cone. No final proof or Step19 complete/score movement claimed.

## Toolchain / replay

Owner Lean4.32.0, pinned Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
The installed cache lacked exactly two leaf objects required for the
actual unbounded Mathlib LinearPMap.adjoint:
Topology/Algebra/Module/LinearPMap and Analysis/InnerProductSpace/LinearPMap.
All their direct dependencies were already available. Their exact source
SHA256s are MATHLIB_SHA256SUMS. Rebuild just these two from unmodified
pinned Mathlib in the local object overlay; prepare_overlay links unchanged
dependency directories, no blanket build or source patch. The two
Mathlib sources are NOT copied into this research packet. No global
library files are modified. Build and all new checks use trust=0 and
warningAsError. Replay verifies previous exact adopted packet and
working source hashes, source pins, and all public axiom reports.
The symbolic/finite rational regression tests are sanity guards only,
not substitutes for the unbounded-generator Lean proof.
