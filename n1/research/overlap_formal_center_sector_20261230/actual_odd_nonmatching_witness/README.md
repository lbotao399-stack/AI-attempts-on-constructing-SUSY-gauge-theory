# Minimal Cartan witnesses for all odd external labels

[Lean client](AllOdd.lean) · [Charged gap](OddGap.lean) · [Proof](PROOF.md) · [Setup, pins and replay](RUN.md) · [Compiler log](replay.txt) · [Kernel replay](kernel.txt)

For **every even side $N\ge20$**, every real Cartan offset $\alpha$ and every one of the **28** odd binary labels, the actual charged half-overlap has complex nullity one. The full adjoint has complex nullity two. Their signed chiral differences are $-1$ and $-2$. On the first charged line, each positive singular value is at least $\sqrt{\pi/200}/N$. For every cohomologous representative and every real $\beta$, the **integrated undivided mass coefficient $[m]Z$ is real and strictly positive**.

The 25 new labels are the 12 paths, the 12 triangles with one pendant edge and the complete graph. Here an edge records a nonzero upper entry of the lifted two-form. The other three labels use the earlier matching theorem. The proof uses the pinned original YM Lean 4.32 graph and the existing single oriented Majorana, equal four-torus sides, all four antiperiodic seams, adjoint Pauli transport and corrected probability Haar measure. No interval oracle, finite list of side lengths, continuum spectral comparison or unproved index law is an input.

## Import

Use `import OddGap` and `open Actual1655.EvenFlux` on the graph described in [RUN.md](RUN.md). The source commit, required previous packets, input receipts, toolchain, dependent objects and commands are pinned there. The public statements expose all hypotheses. In particular, `N : Side`, `hn : 20 ≤ N.val`, `even : N.val = 2*n`, `e : Order N`, `l : Label` and `odd : fluxParity l = true` are explicit.

| Declaration | Output |
|---|---|
| `nonmatching_count` | Exactly one zero on the charged line and charged index $-1$ for the new 25 labels. |
| `odd_counts` | Charged count, full count, charged index and physical ordered trace for all 28 labels. |
| `odd_integral` | For `Labelled b l`, a link-sign transport to the chosen sheet, strictly positive gauge density, full nullity two, zero constant and strictly positive linear coefficient at the transported witness. Also gives integrated reality, positivity and the exact criterion below. |
| `odd_gap` | For any $w$ orthogonal to the kernel of `(firstLine N l α).overlap`, $\|Dw\|^2\ge(\theta/400)\|w\|^2$ where $\theta=2\pi/N^2$. |

## Which object is positive

The trace and singular-value bounds concern the particular signed Cartan backgrounds. The integral runs over **all** gauge fields of the given corrected density. The old `linear_iff_two` uses pointwise nonnegativity on that support, continuity and positive neighborhood mass at a witness. The coefficient saturates a single zero pair. There is no second determinant and no division by the vacuum. Link signs carry the witness to the chosen cohomologous field. The existing spectator pullback remains in force.

For the linear coefficient to be **leading** one still needs
$$
 Z(0)=0\quad\Longleftrightarrow\quad
 \forall U\in\operatorname{tsupport}(\text{gauge density}),\
 \dim_{\mathbb C}\ker D_{\rm adj}(U)\ge 2.
$$
This packet proves that equivalence by using the earlier supplier. It proves neither side unconditionally. There is no support-wide trace or nullity theorem, no equality of partition functions in different flux sectors, no estimate uniform in volume on general gauge fields and no claim about a continuum construction. The explicit inverse-side bound applies only to the first charged line of these witnesses. There is no additional sea mass. The preceding Cartan threshold analysis excludes these signed lifts from strict corrected support at even sides below 20. Other fields at those sides remain outside this result.

## Reuse

The main new steps are a gapped interpolation between two *different* Wilson operators, the cancellation of a winding sign in a noncommuting shear, and a chirality-averaged spin bound. A signed orthogonal coordinate change preserves the Wilson sum when gammas and shifts move together. An integral shear changes that sum. Only the trace index is carried through its interpolation. The physical zero-mode exclusion is proved directly on the original endpoint.
