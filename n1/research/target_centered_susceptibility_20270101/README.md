# Centered mass and two literal bilinear readings

There is a smooth compact-group cutoff which works simultaneously at every fermion period $N=M\,2B$ for fixed sufficiently large $B$. At every such cutoff, for **every real bare coupling**, use the original fine $2N$ lattice, four antiperiodic seams on the fermion lattice, and the original massless partition function. Write $Q$ for the quadratic coefficient of the normalized partition function along
\[
D(m)=mI+(1-m)D.
\]
The normalized polynomial is even. Each of the two lattice bilinears has zero expectation at each site. In units of lattice spacing one, with the identity field matrix, let $W_{uv}$ be the actual ordered two-insertion `Paper.latticeCorrelation` on the constant test $1$, including every diagonal. Then

\[
 Q=3N^4+\tfrac18\sum_{u,v\in\{-,+\}}W_{uv}.
\]

This is a finite-cutoff identity. It keeps the coupling, cutoff, gauge law and denominator fixed while varying a single auxiliary mass. There is no fitted trajectory in the definition of $Q$.

## How to use the proof

Import `TargetCenteredSusceptibility.Grid`. The namespace is `TargetCenteredSusceptibility`. The [joint file](CheckSusceptibility.lean) checks all 159 named declarations.

* [`radii` and `common`](TargetCenteredSusceptibility/Common.lean) construct the cutoffs and [`first_bilinears`](TargetCenteredSusceptibility/Guard.lean) proves the two vanishing statements. For another cutoff, retain the explicit `OnSupport` premise. The index theorem has a radius depending on $B$.
* [`center_all`](TargetCenteredSusceptibility/Tame.lean) identifies the polynomial with the native integral at every complex mass for **any** `IsCutoff`. [`odd_zero` and `contact`](TargetCenteredSusceptibility/Even.lean) use the support condition. [`original_pair`](TargetCenteredSusceptibility/Unmixed.lean) is the displayed identity.
* [`weighted`](TargetCenteredSusceptibility/Minor.lean) uses the actual two-by-two block of the fitted field matrix, even at zero determinant. [`array_bound`](TargetCenteredSusceptibility/Array.lean) turns bounds on the four readings into a price on $Q$ whenever a row recovers the sum of the two original bilinears. [`all_grids`](TargetCenteredSusceptibility/Grid.lean) quantifies once over the cutoff and then over every compatible `OneArray` with that cutoff.

## Role in the construction

This supplies the literal mass response and its two-bilinear reading for the [fixed local additive source](../native_referee_source_packet140_20261230/PR1639-target-hard-two-literal-massless-fixed-local-additive-Pf-source-receiver-dec30.md). See the [coefficient and contact calculation](PROOF.md). The mixed block uses the very same `A.Z i j` and spacing as in [the one-list reconstruction](../target_reconstruction_20261230). No limit or positivity assumption on a continuum theory enters.

An actual selected common array, marked estimates with the original denominator, uniform prices on the readings, and control of any fit change remain to be proved. The constant test touches collisions. Separated product estimates alone do not give its cost. The result supplies neither the complete word comparison nor an inhabitant of the construction root. No milestone or scoring changes.

[Reproduction](RECEIPT.md) · [Declaration inventory](declarations.tsv) · [Joint audit](axioms.json)

Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. The finite Gaussian, sign, raw moment and integrability proofs from `Scalar` through `Vacuum` were developed jointly with Dot. This release separates those proofs into modules and adds the common cutoff, all-order integration and physical reading theorems.
