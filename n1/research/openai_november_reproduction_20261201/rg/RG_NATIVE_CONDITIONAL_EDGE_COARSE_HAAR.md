# Conditional-edge refinement of the native bare coarse torus bound

The [joint bare Haar negative control](RG_NATIVE_FULL_BARE_COARSE_TORUS_HAAR.md) extends to \(\ell=O_{b,q}(\beta^3\log\beta)\) with the same \(O_{b,q}(e^{-q\beta})\) total-variation accuracy on the entire coarse graph. The parameters and nondegenerate grids are those of the earlier result except for the reduced spacing below. In particular \(\beta=4\log N\), the mass is in the same proved near-pole interval with \(b<.77\), and the cut grids bound the actual AP operator on the entire good compact fiber.

## One conditional edge

Freeze the common good exterior and all but the \(M\) pivots of a chosen coarse edge. There is no Wilson plaquette with two active pivots. As in the [marked sparse-suffix bound](RG_SPARSE_SUFFIX_MARKED_HIGH_SPIN_POLYMER_ERROR.md), use the isolated one-link Wilson/Pfaffian laws as independent reference \(\nu_0\), and the positive full Pfaffian divided by its isolated factors is \(e^V\). The closed-walk expansion \(V=\sum_S v_S\) has
\[
 W_a=\sum_S e^{a|S|}\|v_S\|_\infty
 \le C_a M e^{-2c(R-1)/\beta}
\]
for fixed \(a>0\) and sufficiently large \(R/\beta\). Indeed the off-diagonal compressed row sum on this one edge is \(O(\sum_{h\ge1}e^{-c(hR-1)/\beta})\), by the uniform site-block Green bound, and the first closed walks have length two. All these estimates are uniform after freezing other edges: their pivots are just particular values in the same good whole fiber. This is not a bound on the mixed action of the whole graph.

For each term of the absolutely convergent expansion of \(e^V\), let \(U\) be the union of its touched pivots. Conditional on their values, each untouched pivot density has \(L^2\) norm \(\le C\beta^{3/4}\), using the native per-link bounded Pfaffian log oscillation and the uniform stiff Wilson radial comparison. Its convolution contracts \(L^2_0\) by \(e^{-s}\), \(s=c'/\beta\), from the nontrivial-spin bound. Frozen factors between pivots act by Haar isometries. The first untouched pivot supplies an \(L^2\) density, and all remaining ones contract its Haar-centered part. Thus the signed output of that term, minus its own mass times Haar, is at most
\[
 C\beta^{3/4}e^{-s(M-|U|)}\|\text{term}\|_\infty
\]
in TV. This also bounds a term with no untouched pivot, by the trivial oscillation bound after increasing \(C\). Since \(s\le a\), the sum of the support-weighted norms of all terms of \(e^V\) is bounded by \(e^{W_a}\). Dividing by \(E_0e^V\ge e^{-W_a}\) gives a uniform one-edge conditional TV error
\[
 \epsilon=C\beta^{3/4}e^{-sM+2W_a}.
\]

The same proof works for a signed or complex mark \(F\) on this edge with an absolutely summable support expansion \(F=\sum_U F_U\). The difference between its output and its own mass times Haar is bounded by \(\epsilon\sum_U e^{a|U|}\|F_U\|_\infty\); it does not divide by the signed mark mass and does not give a current-relative estimate.

## Assemble without a global mixing assumption

Choose \(M=\lceil A_{b,q}\beta^2\rceil\), \(R=\lceil B_{b,q}\beta\log\beta\rceil\) with \(B_{b,q}\) large enough for \(W_a\le1\), and the smallest power of three \(\ell\ge4MR\). The geometry and exception bound \(O(e^{-c_b\beta^2})\) are inherited. For a bounded test of all coarse edges, replace edge outputs one at a time by independent Haar dummy variables. At each step freeze all other pivot values and the earlier independent dummies, then use the one-edge conditional estimate. This gives \(E_c\epsilon\), with \(E_c\le4e^\beta\); taking \(A_{b,q}\) large gives \(O(e^{-q\beta})\). The same telescope bounds good-fiber marked pushforwards in TV by \(E_c\epsilon\) times a uniform edge support norm of the unchanged mark. Marked bad-exterior mass needs its own absolute bound.

In particular the earlier gauge-invariant coarse plaquette mean \(1/4+O(e^{-q\beta})\) and concentration statement hold at the shorter depth. This compares bare products, not the flowed effective action or the critical mass history. The fixed heavy endpoint is outside the strip; no Ward score changes.
