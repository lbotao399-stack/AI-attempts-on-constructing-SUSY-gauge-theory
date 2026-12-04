# Independent sampling of the physical Wilson Ward determinant

Li Botao (operator), OpenAI Codex (derivation), Wilson–Majorana B08-wilson, [Issue 15][issue], [input b22fcc75][input]. The lower mass is $m=-1/2592$, stiffness $\beta=4\log N$, volume $V=N^4$, and $3\mid N$, $N\ge36$. Keep product Haar $dU$, the original Wilson plaquette energy $E$ and the one-history reference measure $d\mu=e^{-\beta E}dU$. Every row below is the original **undivided**, oriented two-gluino cofactor, including the thermal seam, four clover leaves, two spin projections, prescribed spatial sums and time differences. The two histories are independent. The [November QCD definition of a transported mark][qcd] specifies the initial density times the physical insertion. The [chiral SU(5) normalized reading][su5] uses that insertion's own vacuum under its ferry and test-family hypotheses. We use the actual finite Wilson rows and signed thermal partition $Z_m>0$ for these operations. All squared moments below are in raw units. Division by $Z_m^2$ in the reading divides its squared moment by $Z_m^4$.

## The best common one-history probability for a single contrast

Let $P,\widehat\delta$ denote the [numerator and denominator kernels][rows]. Interchange the two histories and take the mean of the two orders. This leaves each signed double integral unchanged. For real coefficients $u,v$ let $F$ be the resulting symmetric kernel of $uP+v\widehat\delta$, and $M=\iint |F|\,d\mu^2$. After symmetrization this is the determinant pairing of the mixing column $\tau$ with the column $u s-v c$, where $s$ is the supercurrent and $c$ is the mass column. The minus sign follows by swapping the columns of the denominator. Thus its separation rank $r$, the dimension of the span of its one-history sections, is at most four. A zero kernel has zero cost. Suppose $M>0$.

Write $A(x)=\int|F(x,y)|d\mu(y)$ for the absolute weight at gauge history $x$. Draw each history independently with density $q=A/M$ relative to $\mu$. The second moment of $F(x,y)/[q(x)q(y)]$ satisfies
$$
 M^2\ \le\ \iint\frac{F(x,y)^2}{q(x)q(y)}\,d\mu(x)d\mu(y)\ \le\ r M^2.       \tag{1}
$$
The lower bound holds for every probability proposal by Cauchy–Schwarz. The joint density $|F|/M$ attains it. For the upper bound, on $\{A>0\}$ form the integral operator on $L^2(\mu)$ with kernel $F(x,y)/\sqrt{A(x)A(y)}$. Extend its kernel by zero elsewhere. Apply Cauchy–Schwarz in $|F(x,y)|d\mu(y)$, then integrate over $x$. The squared image norm is at most the integral of $|F(x,y)|\,|h(y)|^2/A(y)$, which equals $\|h\|_2^2$ on this support. The operator has rank at most $r$: restrictions to $\{A\ge1/j\}$ on both sides have rank at most $r$, and converge strongly by the contraction bound. Its squared Hilbert–Schmidt norm is therefore at most $r$. That squared norm is the middle expression in (1) divided by $M^2$.

There is an optimal product density evaluable on one history. Express the finite-rank symmetric kernel as $F(x,y)=f(x)^{\mathsf T}J f(y)$, where $f$ consists of $r$ independent real linear combinations of the physical rows and $J$ is its nonsingular symmetric coefficient matrix after removal of null directions. Matrix transposes here are in the real space of measured row coordinates. For each positive definite matrix $B$ put $b(x)=\sqrt{f(x)^{\mathsf T}Bf(x)}$ and integrate $ff^{\mathsf T}/b$ as zero at $f=0$. Iterate
$$
 B_{\rm next}=J\left(\int ff^{\mathsf T}/b\,d\mu\right)J .                   \tag{2}
$$
The integral is finite by boundedness of the rows and positive definite by their independence. If $e^{-s}B\preceq C\preceq e^s B$ in quadratic-form order, the next two matrices satisfy the same bounds with $s/2$. This follows from the scalar square root followed by congruence by $J$. Distances between successive iterates therefore have summable logarithmic multiplicative errors. All iterates lie between fixed positive multiples of the initial matrix, hence converge in matrix norm to a positive definite fixed point. The same inequality gives uniqueness. The distance to the fixed point is at most twice the current distance to the next iterate.

At that fixed point write $Z=\int b\,d\mu$ and sample from $q=b/Z$. The raw second moment equals
$$
 Z^2\,\operatorname{tr}\!\left[B\int ff^{\mathsf T}/b\,d\mu\right]=Z^3.
$$
The probability proportional to $F^2/[q(x)q(y)]\,d\mu^2$ has marginal $q\,d\mu$ on each history. Indeed integrating in $y$ gives $Z^2 f(x)^{\mathsf T}Bf(x)/b(x)=Z^2 b(x)$. For any two comparison densities $q_L,q_R$ Jensen's inequality in this probability bounds their second moment divided by $Z^3$ below by
$$
 \exp\!\left(\int q\log(q/q_L)\,d\mu+\int q\log(q/q_R)\,d\mu\right)\ge1.
$$
Loss of support on a contributing set gives infinite cost. Thus (2) minimizes even over independently chosen left and right laws and attains (1). The entries required in (2) are physical one-history integrals. Calibration by the archived starts gives a different law from calibration on the full gauge integral.

## One common law for the entire bare mass search

Keep $\beta$ fixed at its prescribed value at each $N$. Each two-row insertion is a sum of complementary Pfaffians of size $12V-2$ with mass-independent external rows. The original Wilson matrix is affine in $m$. Each of the six projected undivided rows is therefore a polynomial of degree at most $6V-1$ in $m$, including at every Pfaffian zero. Use as $f$ any independent basis of the real span of the coefficient functions on link space. Its dimension $d$ is at most $36V$. For a single fixed mass the six rows themselves give $d\le6$.

This time use the common positive matrix determined by
$$
 B=\left(\int ff^{\mathsf T}/\sqrt{f^{\mathsf T}Bf}\,d\mu\right)^{-1}.       \tag{3}
$$
Inversion preserves the factor-$1/2$ contraction in multiplicative distance by reversing the order inequalities. The previous convergence proof applies. Taking the trace after multiplication by $B$ gives $\int b\,d\mu=d$. Hence $q=b/d$ is one probability density for **all** masses, numerator and denominator, and their signed linear combinations. This is the finite-dimensional $L^1$ Lewis position; the calculation here proves the required property directly.

For any coefficient column $t$, $|t^{\mathsf T} f(x)|\le b(x)\sqrt{t^{\mathsf T}B^{-1}t}$. Integrating $(t^{\mathsf T}f)^2/b$ gives $t^{\mathsf T}B^{-1}t$. Combining the two facts gives
$$
 |t^{\mathsf T} f(x)|\le b(x)\int |t^{\mathsf T}f|\,d\mu .                 \tag{4}
$$
Apply (4) to each section of a kernel $F$ in the tensor product of this row span with itself, first in $x$, then in $y$. Thus $|F(x,y)|\le b(x)b(y)M$. The same two independent draws obey, simultaneously for all these kernels,
$$
 \left|\frac{F(x,y)}{q(x)q(y)}\right|\le d^2 M,\qquad
 \iint \frac{F^2}{q(x)q(y)}\,d\mu^2\le d^2M^2 .                           \tag{5}
$$
The last inequality uses the exact mean absolute reading $M$. This includes every mass derivative of the **undivided** two-history determinants. The factor in the second moment is at most $36$ for all contrasts at one mass and at most $1296N^8$ for the entire mass polynomial. This is a bound relative to its own absolute integral even if a signed contrast cancels.

A single bounded one-history mean contains all the signs. At $b>0$ let $z=B^{1/2}f/b$. Under (3), $\|z\|=1$ and $\mathbb E_q zz^{\mathsf T}=I/d$. For any kernel with coefficient matrix $J$ in this common basis, its integral is
$$
 \iint F\,d\mu^2
 =d^2(\mathbb E_q z)^{\mathsf T}B^{-1/2}JB^{-1/2}(\mathbb E_q z).
$$
For $K=B^{-1/2}JB^{-1/2}$ this common proposal gives the exact squared moment $d^2\operatorname{tr}(K^{\mathsf T}K)$ by independence and isotropy. If $n$ independent draws from the calibrated physical proposal are available, let $\bar z$ be their mean. At confidence $1-\delta$, put $\varepsilon=(1+\sqrt{2\log(1/\delta)})/\sqrt n$. Then, simultaneously for every such $K$,
$$
 \left|\bar z^{\mathsf T}K\bar z-
 (\mathbb E_qz)^{\mathsf T}K(\mathbb E_qz)\right|
 \le \|K\|\left(2\varepsilon/\sqrt d+\varepsilon^2\right).
$$
Indeed $\|\mathbb E_q z\|\le 1/\sqrt d$ by isotropy, and $\mathbb E\|\bar z-\mathbb E_qz\|\le1/\sqrt n$. Changing one independent observation alters this norm by at most $2/n$. The bounded differences inequality gives deviation at most $\sqrt{2\log(1/\delta)/n}$ above its expectation. Expand the quadratic form on this single event. The expression using the same batch twice serves as a confidence interval center and can have finite-sample bias. The signed physical identity itself uses independent histories.

In particular (3) determines the second tensor moment of $z$. Its **first** moment still contains the signed gauge response. Calibration errors, production of independent equilibrium draws, and the signed margin on the actual mass trajectory are additional requirements for a numerical sign certificate.

## Six-component Haar test and exact finite replay

Reweight the physical Wilson law by $e^{\beta E}$ in each history. Each undivided one-history row then has exactly zero integral. In a separated pair of clover leaves reverse a private link on one leaf. The Haar measure, adjoint Wilson cofactor and other leaf are invariant; the chosen leaf changes sign. Sum over all original leaf pairs and origins. The [signed Haar vacuum is positive][haar]. On each saved field the orientation is positive, so the following check uses its original recorded vacuum-divided six components in order $(c_1,c_2,\tau_1,\tau_2,s_1,s_2)$. The zero-vector test is unchanged by multiplying a field's row by any positive scalar when asking whether its convex hull contains zero.

| Period | Distinct saved gauge fields | Linear functional on each four-origin mean row | Strict lower bound |
|---:|---:|---|---:|
| 36 | 64 | $c_2-5\tau_2-4s_2$ | $8/10^9$ |
| 42 | 6 | $c_2$ | $306/10^9$ |
| 48 | 8 | $-\tau_1$ | $253/10^9$ |

Records from the same Monte Carlo chain can be correlated. The bounds hold for every nonnegative normalized reweighting of these individual checkpoints. At 36 the four mixing and supercurrent components alone admit zero: checkpoints with zero-based indices $2,3,16,20,22$ in chain-major, batch-minor order span a simplex containing it in its interior. Outward barycentric bounds in thousandths are $[83,90],[56,63],[516,534],[259,275],[61,64]$. The alternating four-column minors of its four-by-five projected matrix have a common strict sign. They give the weights after division by their sum. Thus a calibration using only these four rows can pass a null test that fails for the complete six rows.

For the empirical law use uniform checkpoint weights, with independent replacement in both histories. For each symmetrized determinant the table gives certified intervals in thousandths. The signed fraction is the signed integral divided by $M$; the three second moments are in units of $M^2$.

| $N$ | Kernel | Signed fraction | Proposal $A/M$ | Optimal product | Uniform product |
|---:|---|---:|---:|---:|---:|
| 36 | $P$ | $[-759,-758]$ | $[1049,1050]$ | $[1046,1047]$ | $[2822,2824]$ |
| 36 | $\widehat\delta$ | $[-761,-760]$ | $[1047,1048]$ | $[1045,1046]$ | $[3273,3274]$ |
| 42 | $P$ | $[641,642]$ | $[1286,1287]$ | $[1281,1282]$ | $[1922,1924]$ |
| 42 | $\widehat\delta$ | $[790,791]$ | $[1173,1174]$ | $[1170,1171]$ | $[1887,1888]$ |
| 48 | $P$ | $[997,998]$ | $[1186,1188]$ | $[1175,1177]$ | $[1535,1537]$ |
| 48 | $\widehat\delta$ | $[967,969]$ | $[1202,1204]$ | $[1191,1193]$ | $[2153,2155]$ |

The [verifier](verify_ward_product_sampling.py) reloads the digested records and propagates rational enclosures of all entries. For the optimum it selects a rational trial probability using a floating-point iteration. For the lower squared-entry matrix the objective as a function of checkpoint probabilities is convex since $1/(xy)$ is jointly convex on the positive quadrant. Its tangent at the trial gives a rational global lower bound by minimizing that affine function over the simplex. Evaluation of the upper squared-entry matrix at the trial gives the upper bound. The [separate internal AI review](ward_sampling_moment_review.md) includes a second derivation and replay. The empirical signed fractions concern the archived support. The lower-endpoint sign required by B08.3.3 on the unrestricted Wilson measure is open.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b22fcc75c728668bb62304cb6fb3354fb5084cec
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[rows]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/single_history_ward_moments.md
[haar]: ward_recorded_energy_response.md
