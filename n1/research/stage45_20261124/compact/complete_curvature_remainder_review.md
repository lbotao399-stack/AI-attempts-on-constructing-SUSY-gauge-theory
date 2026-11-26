# Independent AI review of the complete curvature remainder calculations

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Author reviewed: the separately tasked compact agent.
This is an AI algebraic and scope review, not external human refereeing.

Reviewed in full:

- [Covariant first-curvature homotopy](covariant_first_curvature_homotopy.md).
- [Complete word decomposition](full_word_curvature_and_difference.md).
- [Grouped curvature difference](grouped_free_curvature_difference.md).

The reviewer contributed the earlier grouped fermion estimate and a
suggestion to test a global scalar lifting mechanism. Neither of those
contributions is the subject of this independent mathematical review.

## Exact homotopy and the complete cube

The interval endpoint terms in the stated signed prism telescope to
the cubical chain identity. This supplies the exact decomposition
of a two-chain into the chosen filling of its link boundary and
the boundary of its three-chain prism. The construction costs one
additional distance moment and does not identify a winding word
with a cover boundary.

The two ordered three-swap routes from the path \(ijk\) to \(kji\)
give exactly the six-face group identity. Moving its right factors
to the left gives the negative of the standard oriented cube
boundary in the author's boundary convention. The author has
stated that overall sign explicitly; it does not change the norm.
Expanding only to the second selected nonidentity factor gives
fifteen full two-curvature terms with their complete suffixes.

Changing each face to its fixed root path introduces an exact
difference of two conjugations. A filled path discrepancy contributes
one curvature chord, which multiplies the existing face curvature.
The stated counts give
\[
15\delta^2+24(|x|_1+1)^2\delta^2
\le64(|x|_1+2)^2\delta^2.
\]
The length of every complete coefficient support is linear in
\(|x|_1+3\), so the stated fourth-moment rooted envelope with factor
4096 has no hidden exponential filling-area cost.

The reviewer executed

~~~sh
python -I -B n1/research/stage45_20261124/compact/verify_covariant_homotopy.py
~~~

It exited with status zero: 1,296 oriented-chain identities and
64 noncommuting cube identities passed. This finite replay is
distinct from the written infinite-sum locality estimate.

## The complete twenty-one-channel word identity

The sorting construction writes the original word as its actual
transported plaquettes and keeps every partial-product suffix.
Applying the exact three-mark SU(2) identity therefore leaves
\[
\frac14\operatorname{Tr}
       \left(\sum_i\varepsilon_iT_i\right)^2
\]
and the complete radial and three-chord terms, with no degree
truncation. The radial four-chord terms are bounded by folding
one chord of norm at most two into its coefficient.

For each transported plaquette, the stepwise identity
\[
T_i-s_{\alpha_i}(x)
=\sum_r\operatorname{Ad}(P_i^{[r]})
       \nabla^U_{z_{r+1}-z_r}s_{\alpha_i}(z_r)
\]
is exact, including negative edges. The complete pair identity
\[
T_iT_j-S_iS_j=(T_i-S_i)T_j+S_i(T_j-S_j)
\]
retains all nonlinear cross terms. It does not require commutation.

The accepted clover convention gives
\(-iF_\alpha=\tfrac14\sum_p\operatorname{Ad}(P_p)s_\alpha(y_p)\).
Its four path lengths are \(0,1,2,1\), so its difference from
the root plaquette is bounded by one complete covariant-difference
envelope. This verifies both the minus sign and the normalization
of the local quadratic in equation (13) of the reviewed note.
Its six diagonal coefficients are \(-A_\alpha^2/4\); its fifteen
off-diagonal coefficients are \(-A_\alpha A_\beta/2\).
All complementary-plane pairs, including the orientation-odd
combination, remain.

The bounds \(m^3\), \(m^2(n+2)+m^2\), and
\(m\le n(n-1)/2\) give the stated sixth- and fifth-degree
polynomial costs. A support length \(16(n+2)\) covers the full
prefixes, each marked plaquette, complete suffix and folded
fourth chord. The complete rooted envelope consequently has
the displayed factor
\[
32(n+2)^7e^{(16a+24\rho)(n+2)}.
\]
The seventh term of the positive exponential series proves the
claimed explicit conversion from the stronger word norm.

This is a genuine local decomposition, rather than an inference
from equality of two globally summed Hessians. The distinct
finite-cutoff C13 coefficient prescription is correctly retained
as an additional exact matching operation.

The coordinating reviewer also executed

~~~sh
python -I -B n1/research/stage45_20261124/compact/verify_full_word_factorization.py
~~~

It exited with status zero. All twenty-four noncommuting rational
word cases passed, including negative edges, full transported
remainders, the complete area coefficients, and all twenty-one
clover pairs. The saved certificate records this finite scope.

## The derivative mean and fixed grouping

Multiplying each complete fine alias by its actual difference
factor costs \(20m/L\) for nonzero alias maximum \(m\).
It changes the summable maximum-denominator estimate into the
complete finite harmonic product. The exact bound
\[
\left(1+2\sum_{s=1}^{(L-1)/2}\frac1{s+1}\right)^4
\le16(1+\log L)^4
\]
gives \(5662310400M_K(1+\log L)^4L^{-3}\), as stated.
The physical-alias cancellation remains valid after multiplying
by its additional holomorphic difference factor.

The complete rooted derivative bound therefore yields the scalar
linear gain
\[
3L^4
 [M_{\rm curvature}(a)L^{-2}]
 [4M_{\rm curvature}(a)(1+\log L)^4L^{-3}]
=\frac{12M_{\rm curvature}(a)^2(1+\log L)^4}{L}.
\]
The author's noncircular grouping choice is valid:
\[
k^4\le2^{k/2}\quad(k\ge64),\qquad
\frac{3^k}{(1+k\log3)^4}
\ge\frac{2^k}{81}.
\]
The threshold \(2^k\ge31104M_{\rm curvature}(a_0)^2\)
makes the displayed scalar gain at most \(1/32\).
The cubic threshold gives the same bound for the other remainder.

## Acceptance and exact boundary

Accept these three results within their stated algebraic and flat
linear scope. They retain every original coefficient and all
windings covered by their declarations.

Their use on an actual scalar output still needs the complete
nonlinear stationary-curvature map, a controlled generated
classical coefficient norm, and a positive normalized treatment
of rough histories. The entire classical difference divided by
\(g^2\) remains in that problem. Linear contraction does not make
it a uniformly small interaction at fixed curvature.
No C15 completion or additional score follows from this review.
