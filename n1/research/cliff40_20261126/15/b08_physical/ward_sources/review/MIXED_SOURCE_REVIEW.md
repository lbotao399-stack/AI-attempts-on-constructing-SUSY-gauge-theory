# Independent review of the complete mixed-source envelope

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating `/root` agent.
The argument for equation (27a) was contributed by the distinct
`b08_direct_ward` agent while reviewing the physical-source note. This
file independently checks that contribution; its contributor does not
count as its independent reviewer. The complete-saturation theorem is
an explicitly cited, separately reviewed input, coauthored by this
reviewer. This is an internal AI review.

Reviewed physical-source proof SHA-256:
`af023e7530e0bc420d33db95cca88ea7e38beed3c1fc7ff7daf79db6a8071d65`.

**Verdict: equation (27a) is correct at its stated actual conditional
law, with all source parities present.**

For any even total source degree, complete saturation gives the factor
`q^(6 V_c)` and at most `sqrt(M/q)` per canonical fine row. The
inequality remains valid when the retained-degree exponent is exhausted,
because replacing `q^max(6 V_c-k,0)` by `q^(6 V_c-k)` only increases
the upper bound. Odd total coefficients vanish; keeping them in the
nonnegative majorant is allowed. This controls all mixed physical and
colored subsets, including odd/odd subsets that an even-only physical
source bound would miss.

Sum the full subset majorant before expectation. The original colored
rows have norm one, so they contribute at most
`exp(sqrt(M/q) sum_colored rho_j)`. Equation (12) bounds the complete
physical-row contribution by a nonnegative linear combination of
`g |z_e|`, with total coefficient `A_source`. When `A_source>0`, divide
those coefficients by their sum. Jensen's inequality for the square,
followed by Jensen's inequality for its exponential, gives

\[
 \mathbb E\exp\!\left[
 t_0\left(\sum_e\frac{a_e}{A_{\rm source}}|z_e|\right)^2
 \right]
 \le\sum_e\frac{a_e}{A_{\rm source}}
             \mathbb E e^{t_0|z_e|^2}\le B,
 \qquad a_e\ge0,\quad\sum_ea_e=A_{\rm source}.
\]

Here `a_e` denotes only the coefficients already present in that
displayed nonnegative row bound; it is not a new gauge coordinate.
No independence of fine links is used. Young's exact inequality

\[
 \sqrt{M/q}\,g A_{\rm source},z
 \le t_0 z^2+\frac{M g^2 A_{\rm source}^2}{4t_0q}
\]

therefore proves

\[
 \frac{\|\mathcal Z_{\rm mixed}\|_\rho}{H_{\rm lift}}
 \le q^{6V_c} B
 \exp\!\left[
 \sqrt{M/q}\sum_{j\ {\rm colored}}\rho_j
       +\frac{M g^2 A_{\rm source}^2}{4t_0q}\right].
\]

When `A_source=0`, the colored-only bound proves the result directly
because `B>=1`. This argument keeps the entire terminating physical
polynomial and the complete original colored-source family. The
exponential is only a positive majorant, not a replacement of the
original functional.

The source note correctly requires a uniform compact coefficient price
for arbitrary gauge-dependent spectator polynomials, or leaves that
price inside the same expectation. It does not multiply the even-only
physical envelope by a colored envelope and discard odd/odd terms.

I also replayed the final authored physical-source verifier successfully;
its finite Clifford and quaternion checks do not purport to prove the
probability input above. The estimate supplies no raw determinant lower
bound, no all-coarse-domain comparison, and no new B08 prerequisite.
