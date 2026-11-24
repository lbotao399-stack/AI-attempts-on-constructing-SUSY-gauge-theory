# Full analytic response on a moving set of coarse Wilson links

Operator Li Botao. Derivation by OpenAI Codex, 24 November 2026. Wilson–Majorana C12/C13 at the first compact averaged block. Scientific input `ba08d49c2c271126511cdea26f640480ad56430b`. The October pure-gauge `absolute_push` theorem differentiates a specified moving window of coarse links against the same positive conditional law, with the zeroth push of the absolute fine insertion as its majorant. Here the explicit Wilson–Majorana kernel gives an all-order absolute Taylor bound, including its Grassmann logarithm. [October conditional integral](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RemainderComparison/Relative.lean#L130-L139)

## 1. Use the actual compact conditional law

Fix any real compact coarse configuration $\bar U$. For each positive coarse edge $e$, let $M_e$ be the arithmetic average of its 81 fine path transports from the averaged kernel and let $t=4\kappa/g^2$, with $\kappa$ the gauge blocking precision. Each $\|M_e\|\le1$. At zero external and retained Grassmann variables the gauge density is the Wilson weight times the normalized gauge kernels and $3^{-6V_c}\operatorname{Pf}(CL)/\operatorname{Pf}(C)$, where $V_c$ counts coarse cells and $L=D_W+Q^\dagger Q$ contains the complete forest coisometry $Q$. This body is positive for every original gauge configuration and every $|m|\le1/2592$: the real Majorana Pfaffian is positive at large positive mass, has no zero for positive mass by accretivity, and has no zero on the signed interval by the full lifted gap. The gauge denominators are positive Haar integrals. Write $\mathbb E_{\bar U}$ for this normalized probability. All original fine links remain integrated. [Exact averaged kernel and complete source law, equations (1)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage35_followup_20261124/gauge/averaged_compact_block.md) · [Uniform lifted accretivity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md)

Multiply any chosen coarse links on the left by $\exp X_e$, expanding $X_e$ in the three fundamental Pauli generators $-i\sigma_j/2$ with complex coordinates of radii $r_{ej}\ge0$. Directions of zero radius may be left fixed. Take the sum of absolute Taylor coefficients with their radius products, using the matrix operator norm on matrix coefficients and the ordered exterior-monomial norm on Grassmann coefficients. These norms are submultiplicative. Set $h_e=\sum_j r_{ej}/2$ over the three Pauli coordinates and

$$
 c=t\sum_{e\ {\rm varied\ edges}}(e^{h_e}-1).
$$

The exact Radon–Nikodym multiplier in the unnormalized integral is

$$
 R=\exp\!\left[\frac t2\sum_{e\ {\rm varied\ edges}}
 \operatorname{tr}_{\mathbf2}\!\left(\bar U_e^{-1}(e^{-X_e}-1)M_e\right)\right].
$$

The gauge-kernel denominators depend only on fine paths, so cancel exactly. The exponential series, $|\operatorname{tr}_{\mathbf2}A|/2\le\|A\|$, and $\|X_e\|_r\le h_e$ give $\|R\|_r\le e^c$ and $\|R-1\|_r\le e^c-1$ pointwise. For $c<\log2$ the real-body-normalized vacuum $\mathbb E_{\bar U} R$ is invertible in this Taylor algebra with inverse norm at most $(2-e^c)^{-1}$. For any integrable fixed fine insertion $F$ valued in the finite exterior coefficient algebra,

$$
 \left\|\frac{\mathbb E_{\bar U}(RF)}{\mathbb E_{\bar U} R}\right\|_r
 \le\frac{e^c}{2-e^c}\,\mathbb E_{\bar U}\|F\|.
$$

## 2. Complete original and retained sources and their logarithm

Keep the physical coefficient matrix $F$ of the original source rows, which may depend on the fine gauge links but is fixed when $\bar U$ varies. Write $s_F=\sum_k r_{\eta_k}\sup_U\|F_k(U)\|_2$ over the supplied original rows, and $s_\chi=\sum_i r_{\chi_i}$ over all retained Grassmann coordinates. The full fine Gaussian exponent from the cited equation (4) is

$$
 B=-\tfrac12\chi^TCD'\chi+\sqrt3\,\eta^T FL^{-1}Q^\dagger\chi-
       \tfrac12\eta^T FL^{-1} C^{-1} F^T\eta,
 \qquad D'=3-3QL^{-1}Q^\dagger .
$$

Since $\|Q\|=\|C\|=1$ and $\|L^{-1}\|\le M=2592$, each ordered exterior monomial coefficient is bounded by the associated matrix-entry estimate and triangle inequality. In particular

$$
 \|B\|_r\le D=\tfrac12(3+3M)s_\chi^2+\sqrt3 M s_\chi s_F+\tfrac12 M s_F^2.
$$

For the normalized logarithm relative to the real coarse scalar value all coefficients come from $\mathbb E_{\bar U}(R e^B)$. Its joint scalar constant is one. If $c+D<\log2$, then

$$
 \|\mathbb E_{\bar U}(R e^B)-1\|_r\le e^{c+D}-1,
 \qquad
 \|\log\mathbb E_{\bar U}(R e^B)\|_r\le-\log(2-e^{c+D}).
$$

Indeed $R e^B$ is a single exponential in the even coefficient algebra, and its exponent has zero constant and norm at most $c+D$. Use the absolutely convergent logarithm series for the second bound. For any fixed measurable set $E$ of fine compact gauge configurations the normalized marked functional satisfies

$$
 \left\|\frac{\mathbb E_{\bar U}(\mathbf1_E R e^B)}{\mathbb E_{\bar U}(R e^B)}\right\|_r
 \le \frac{e^{c+D}}{2-e^{c+D}}\,\mathbb P_{\bar U}(E).
$$

The numerator bound follows coefficientwise at each fine field and the denominator bound from its Neumann series. Hard indicators need no differentiability. If the definition of the event varies with $\bar U$, its additional variation must be included separately. All displayed bounds allow independent radii, every spin/color component and every insertion degree satisfying the sum budget. With a fixed number of local sources and nonzero link directions, the bounds are uniform in physical volume and all real compact centers. Fixed nonzero radius on every link or Grassmann variable of a growing lattice violates the stated budget. Differentiation with respect to one coarse edge inserts a function of its 81 fine paths under the full compact law; the estimates above do not make its mean independent of distant real coarse links. The spatially weighted intrinsic logarithm and the multi-step RG estimate remain open.
