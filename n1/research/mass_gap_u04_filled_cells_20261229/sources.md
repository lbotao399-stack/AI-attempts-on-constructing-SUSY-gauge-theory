# Where the filled-cell estimates come from

The closest single November passage is **pp. 1038–1040**, beginning
with **(126.22)**. The walk is in the unnumbered argument immediately
before **(126.24)**. Equation **(126.25)** specifies different flag
norms for the three arrays. None of these three equations asserts
the desired all-cell estimate on the present adjoint theory.

The references below use the [November PDF at 6ca21d98](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
with Git blob `693327be07b624cd7c98344da10f6c6bab533fbb`.
Page numbers refer to that file. The Lean proofs do not import a
claim about the PDF as a theorem.

## Source map

| November location | What to take from it | Additional obligation here |
|---|---|---|
| (118.10), (119.3)–(119.5), pp. 951–957 | Regular exponent and exceptional packing, exact step, cover scale, anchor norm and hit norm | An exact expansion of the weighted field word on the chosen schedule. For a packing cost, sum over its assigned nonempty flag sets. |
| (13.6)–(13.11), pp. 163–165 | Weak logarithms in the fine gauge, Gaussian variation, curvature and the powers of $L$ for the three parts of the small-support linear response | Higher differentiation orders, adjoint spin slots and the moving schedule. See [Integration](../overlap_adjoint_20261205/overlap_order_integration_dec26.md) and [Kernels](../overlap_adjoint_20261205/overlap_order_kernels_dec26.md). |
| (120.5), (120.7), pp. 977, 979 | Subtractions for the two-leg operation and relative sizes of the regular, fitted and exceptional terms | The extension must pay the flagged attachments of the actual differentiated entry. A small unmarked interaction alone supplies no estimate on a marked derivative. |
| (126.4)–(126.6), p. 1024 | A linear source and scalar of order $L^{-w}$, its Taylor estimate with one further inverse power, and the extension kernels | [Columns](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) and [Products §3](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md#3-uniform-bounds-and-the-second-start) extend the dimension and derivative ranges and pass to physical smears. The $L^4$ preimages enter before the linear cost $T_l$ is fixed. |
| (126.8)–(126.17), pp. 1026–1036 | Weighted legs, range errors, weak comparison, output bounds and relocation of a regular test with its correction | Retain the actual anchors and the flag labels. In particular (126.17) changes the tested patch and adds a difference term. Dropping that difference would alter the identity. |
| (126.21)–(126.23), pp. 1037–1038 | Source basis, rooted radius norm, evaluated connected exponent minus compensation on actual flagged intersections | [Connected (1)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md) uses the absolute sum over sets inside each root norm even for overlapping smeared labels. Its cost is the starting point for the order sum. |
| Proof before (126.24), p. 1039 | Visit selected sites in an enlarged cover. The November walk has length at most $64bn(X)$, and reducing $3/2$ to $11/8$ leaves a factor $e^{-s_v/(512b)}$. | Here separation is in physical units and is imposed **between groups**. The diameter bound of [Products §5](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md#5-separated-groups-and-measured-operators) gives a walk at cost $O(b_l a_l)$ per cover unit. [FilledWalk](FilledWalk.lean) turns such a traversal into the lower bound for $n$. |
| (126.24)–(126.25), pp. 1039–1040 | Uniformity in the number of eligible groups. Take the supremum over the prescribed nonempty flag sets for the compensation on each support, but the **sum** for the labelled packing. | The fixed radius $16$ and support exponent $11/8$ in those statements cannot be substituted for the radii and reserves of the adjoint proof. [Fixed marks](../overlap_adjoint_20261205/overlap_order_marks_dec26.md) is where the additional marked-order bookkeeping enters. |
| (127.1)–(127.4), pp. 1040–1041 | A measured operator on an already interacting state, the density identity and the ordered contraction rule | Produce signed actions of the actual operators, including contacts. The pure estimate for lattice fields can use terminal level zero and $Y=1$. No coincident real-time operator limit is involved. |

## Distinctions that matter for a proof

1. The November source algebra at (126.22) allows finitely many
   alternatives at a site and separates distinct source sites at
   both ends of the step. Applying that theorem separately to every
   smeared lattice point would lose uniformity. The adjoint argument
   uses square-zero original labels, collects contributions with
   their original supports, and pays products of the rooted sums.
2. The mixed estimate [Products (10)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md#5-separated-groups-and-measured-operators)
   allows a constant depending on the finite word. Use its geometric
   walk. The **uniform** induction instead uses the per-order
   majorants of Connected (3), [Limits (2)–(5)](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md#3-a-bound-independent-of-the-number-of-groups)
   and separate bounds on individual groups.
3. For the unmarked background, [Reflection §4](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md)
   gives an absolute exponential cost on the fixed terminal level.
   Its (10) is an integrated **lower** bound for the vacuum. The
   latter enters after the undivided estimate proved here.
4. The schedule notes use their specified massless reference.
   The [common residual trajectory](../mass_gap_d01_common_residual_trajectory_20261229/README.md)
   has its own [ordinary product comparison](../mass_gap_d01_common_residual_trajectory_20261229/products.md).
   An application must check the source estimates, scalar removal
   and normalization on one and the same regulator. This packet
   makes no inference from a fixed finite-list comparison to a
   bound uniform in all the filled copies.

[Proof](proof.md) · [Remaining inputs](bridge.md) · [Scope](README.md)
