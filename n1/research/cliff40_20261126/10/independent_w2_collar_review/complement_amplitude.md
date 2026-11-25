# An event-weighted C15 complement check under the unchanged tagged law

Numerical check for the **bare residual**, not C15 itself. Source: [pinned W5 tagged expectation Eq. (4), ordered derivatives (9)–(11), complex ratio (13)–(15)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L45-L275). Use the same real tagged law $\nu_V$ on $(U,t)$ and the unmodified normalization $\rho_{k-1}(V)$.

On each seam-free side-9 whole-cell patch $P$, put $A_P=\{ U:\delta_P(U)>2.668113\cdot10^{-7}\}$, with $\delta_P$ the maximum internal adjoint plaquette defect. Do not condition, discard or retune this event; for every residual block insert the identity $1=1_{A_P^c}+1_{A_P}$ in the original integral. The event is measurable in its own patch, does not depend on the coarse source $V$, and when extracting bare analytic mark coefficients is a function of the *real* $U$, not of marked complex fields.

## Uniform local amplitude, including for rough compact backgrounds

The compact point-evaluation estimate of the side-9 radius proof gives $\|\pi_y G_U\iota_x\|\le K=0.31$ for every pair of fiber projections and every compact $U$, at $m=0$. Each exterior residual block adds a single compact Wilson hop/projector of norm at most 1. Let $\mu=2\cdot10^{-9}$ be the bound on the combined two ordered fine marks' outer relative link increment and $d=8\mu+(1+\mu)^8-1$ as in W2. Comparing the marked bare inverse to its own compact background gives $\mu K+(1+\mu)Kd/(D-d)$ for the difference of each exterior residual block, with $D=0.19577$. At half of each fine radius factor 3 covers all positive-degree Cauchy coefficients. Thus the sum in norm of every block on $A_P$ is bounded uniformly by
$$
B_{\max}=K+3K\left(\mu+(1+\mu)d/(D-d)\right)<0.310000154 .
$$
No absolute compact gauge or volume hypothesis is needed here beyond the specified patch. This applies to testing the bare block or an amplitude $F$ with a **separately proven** complete joint bound of the indicated form. It is not a bound on the whole Pfaffian/source amplitude. Fine marks which also alter the actual incoming body or tags would need their own terms.

Consequently, for a fixed coarse real $V$, the norm of the expectation of a bad-patch block, or its fine-mark coefficient norm, is at most $B_{\max}\nu_V(A_P)$. This uses the triangle inequality under the actual law; no independently reweighted bad sector. For coarse complex markings obeying W5 Eq. (15), put $R(z)=\mathrm{noise}(V(z))/\mathrm{noise}(V)$. The same-law analytic quantity is
$$
\frac{\mathbb E_{\nu_V}^{\mathrm{tag}}[1_{A_P}F(z)R(z)]}{\mathbb E_{\nu_V}^{\mathrm{tag}}R(z)} .
$$
W5 gives $|R(z)|\le3/2$ and $|\mathbb E R(z)|\ge1/2$, hence an at-most-three amplification of the same local event-weighted sup bound (and of the sum over separately controlled fine coefficients). For a coarse Cauchy jet with prescribed positive radii $r_i$, the coefficient theorem multiplies this sup by $\prod_i r_i^{-\alpha_i}$; this is volume-independent for bounded direction $\ell_1$ budget as in Eq. (15), but can cost with the number, size and support of directions. At first order for a coarse direction $a$ and explicitly $V$-independent $F$, Eq. (9) immediately gives $\|\partial_a\mathbb E[1_{A_P}F]\|\le2\|F\|_\infty\nu_V(A_P)\,\beta\,\mathrm{penalty}\sum_b\|a_b\|$, without missing the denominator's covariance term.

## What makes the averaged 81×81 comparison contract

If $p\ge\sup_{P,V}\nu_V(A_P)$, with the supremum taken over the intended coarse Healthy domain, the real tagged *single-block* majorant is at most the previously certified good fold plus $B_{\max}p\,h\mathbf1^T$. The use of $1$ rather than $1-p$ against the good fold avoids presuming exact equality of different patch probabilities. The same h counts expose large unweighted complement prefactors: at most 2711.881346...×p per row and 1807.920897...×p per column. Fixed positive dual weights for the good q=0.90 envelope allow p strictly below $2.71374616775\ldots$×10^-5 (right), with left ceiling $4.06112164903\ldots$×10^-5. At p=2×10^-5 the verified rational upper bounds for the averaged bare ratios round to:
- q_R ≤ 0.973698544;
- q_L ≤ 0.949247400.

The local event contains 31,104 internal plaquettes, so a naïve union argument would require uniform conditional probability at most about $6.43004\times10^{-10}$ per fine plaquette beyond that tiny cap. This is a **sufficient input target only**. Neither positive support nor the known comparison of coarse noise factors implies it. The global event that any of $N$ patches fails would instead cost up to $Np$ by a union bound, so do not use it in a volume-uniform proof.

## The missing local law estimate

An average of each transfer block is **not** a bound on an average of a product of transfers on the same sampled field. A single shared bad event of probability $p$ can give $\mathbb E\prod_{\ell=1}^n 1_{A_\ell}=p$ rather than $p^n$ even for disjoint scopes in a correlated law. Conditioning on blocks that overlap $P$ can reveal $A_P$ exactly. Likewise the period-independent Cauchy collar yields no decay when a coarse score footprint lies far away; positive input density and Eq. (4) alone are not a spatial mixing theorem. A sufficient next lemma must give a **rooted joint tail or connected cumulant bound under the same normalized tagged law**, with a quantitative price for geometrical overlap, source/forced label restoration and the actual Pfaffian denominator. A concrete finite target is to bound products of $1_{A_P}$ for disjoint, separated fine patches uniformly over all intended Healthy $V$, then account for overlap by grouping in the original conflict graph and pay the W5 connected-support exponent. Without this, the numerical fold is a one-block check, not a new resolvent expansion or a summable W5 aggregate.

Reproduce from this directory with **OPENBLAS_NUM_THREADS=1 python3 check_complement.py**. The script uses the already certified fixed 81×81 identity fold and exact fractions for every reported threshold, not for the preliminary positive weight proposal.
