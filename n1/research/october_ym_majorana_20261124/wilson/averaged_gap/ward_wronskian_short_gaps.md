# A lower bound for the physical Wronskian from two neighboring short gaps

Issue 149, Wilson–Majorana B08.3, Li Botao and OpenAI Codex. Input `631d2c1`. For the two original spin Gram matrices, compute the positive tensor Wronskian $\mathcal W(s)$ by the [original centered differences, (1)][wronskian]. On the physical torus of side $N$, put $h_s=N/2-s$. At integer gaps $l,l+1,t$ with separated neighboring cuts and $l+1\le t<N/2$, suppose $\mathcal W(l)$ is positive definite. Let $r_l$ be the least eigenvalue of
$$
 \frac{h_l}{h_{l+1}}\,
 \mathcal W(l)^{-1/2}\mathcal W(l+1)\mathcal W(l)^{-1/2}.
$$
Then $0<r_l\le1$ and
$$
 \mathcal W(t)\succeq \frac{h_t}{h_l}\,r_l^{\,t-l}\mathcal W(l).           \tag{1}
$$
Only the four original neighboring gaps $l-1,l,l+1,l+2$ are needed to evaluate the right side.

**Finite-period proof.** In the [thermal midpoint representation, (3)][wronskian] the positive transition matrices are $H_i$, the signed transfer energies are $E_i$, and
$$
 \frac{\mathcal W(s)}{h_s}
 =2\sum_{i,j\;{\rm transitions}}
 |\sinh E_i-\sinh E_j|\,(H_i\otimes H_j)
 \int_0^{|E_i-E_j|}\cosh(h_s v)\,dv.                                   \tag{2}
$$
The two signs before taking absolute values agree because $\sinh$ increases. The formula is valid at odd as well as even $N$. In a fixed nonzero tensor direction $x$, denote the quadratic form of (2) by $w_x(s)$. Splitting the hyperbolic cosine into its two exponentials makes $w_x(s)$ the integral of $e^{h_s v}$ against a positive symmetric measure independent of $s$. The finitely separated cuts ensure convergence. All the integrands are strictly positive for each real $h_s$, so the initial positive definiteness gives positive definiteness throughout the interior. The integrand $\cosh(h_s v)$ decreases as $s$ increases toward the midpoint. Consequently $w_x(l+1)/w_x(l)\le1$. Cauchy–Schwarz on the same symmetric measure gives
$$
 w_x(s)^2\le w_x(s-1)w_x(s+1).
$$
The consecutive ratios are nondecreasing. The first ratio is bounded below by $r_l$ in every direction. Multiplication of the remaining ratios proves (1).

**Only short-gap data at the running and massive endpoints.** Take $t=N/3$ on $3\mid N$, $g^2=4/\beta=K_0/\log N$, with fixed $K_0>0$. Define $b_N$ as the largest of the numbers
$$
 \frac{h_t}{h_l}\,\lambda_{\min}(\mathcal W(l))\,r_l^{\,t-l},
 \qquad 4\le l\le 4+\lfloor\log\log N\rfloor,                           \tag{3}
$$
using only positive-definite $\mathcal W(l)$ and setting the maximum to zero if none qualify. These are four-dimensional matrices of vacuum-normalized physical correlations. For all sufficiently large $N$ they give
$$
 0<b_N\le\lambda_{\min}\mathcal W(t),\qquad
 \frac{\log b_N}{N}\longrightarrow-\frac{2M}{3},
 \quad
 M=
 \begin{cases}
  0,& m=\pm12/(25\beta),\\
  \log(2593/2592),&m=1/2592.
 \end{cases}                                                             \tag{4}
$$

At each fixed disjoint gap $l$, the physical matrices $g^{-4}\mathcal W(l)$ converge to the vacuum-normalized free Wilson–Maxwell tensor Wronskian in divided-clover units. This follows by multiplying the fixed-gap spin matrix limits at $l-1,l,l+1$. In that limit each spin Gram is a positive Laplace transform on energies $E\ge M$. The negative centered derivative of each term brings the factor $\sinh E$. Thus the free tensor Wronskian is a positive matrix Laplace transform on energies $\omega=E+E'\ge 2M$ with the nonnegative weight $\sinh E+\sinh E'$ on the product of the two plane measures and its tensor-factor exchange. For each $\epsilon>0$ the mass of this matrix measure in $[2M,2M+\epsilon/2]$ is positive definite. Indeed both plane measures are positive definite on compact energy bands strictly inside $(M,M+\epsilon/4)$ by the two independent projected shell tests, so the weight is strictly positive on their product. [Massless projected shells][massless] · [Massive projected shells and fixed-gap comparison][massive] · [All-period running limit][running]

For $l$ large the free tensor contribution above $2M+\epsilon$ has norm at most $C_\epsilon e^{-(2M+\epsilon)l}$ by the finite moment at a fixed separated gap. The low band bounds the full tensor below by $c_\epsilon e^{-(2M+\epsilon/2)l}I$. In the complementary band $\omega\le2M+\epsilon$ an extra step costs at most $2M+\epsilon$ in the negative logarithm. The least generalized eigenvalue at the two free gaps therefore has lower limit at least $e^{-(2M+\epsilon)}$. It is at most $e^{-2M}$ since every energy is at least $2M$. Sending $\epsilon$ to zero gives its limit $e^{-2M}$.

For each fixed $l$, the two scaled physical matrices pass to the free pair and $h_l/h_{l+1}\to1$. The logarithm of $\lambda_{\min}\mathcal W(l)$ divided by $N$ tends to zero. This follows from its strictly positive divided-clover free limit and $4\log g=O(\log\log N)$. Keeping this $l$ in (3) before increasing it gives $\liminf_N N^{-1}\log b_N\ge-2M/3$. Equation (1) and the original unrestricted upper rate of the physical tensor at $N/3$ give the reverse bound. No estimate of the rate of approach to the free limit at a growing gap has been used. [Physical endpoint rates][wronskian] · [All-period angular endpoint rates][running]

For finite input intervals, suppose $D_s\preceq\mathcal W(s)\preceq U_s$ are certified Hermitian enclosures at the short gaps. In (3) use only pairs for which $D_l,D_{l+1}$ are positive definite, substitute $\lambda_{\min}(D_l)$ for the first factor and use
$$
 \frac{h_l}{h_{l+1}}\lambda_{\min}(U_l^{-1/2}D_{l+1}U_l^{-1/2})
$$
for $r_l$. The quadratic-form quotient immediately bounds this value above by $r_l$, so the resulting number remains a lower bound. If $\|U_s-D_s\|/g^4\to0$ at each fixed short gap, the fixed-$l$ proof of (4) gives the same limiting rate for these lower bounds. This finite test only needs certified enclosures of the initial short matrices.

**The local source radius.** In the [first-coarse Dirichlet source bound, (3)](first_coarse_endpoint_boxes.md), let $a=\log(51/49)$ and keep the same temporal exponent $\alpha$. It equals $M$ at the massive endpoint, and is positive and tends to zero at the two running endpoints. For $b_N>0$ use the integer radius
$$
 R_N=\left\lceil
 \frac{(\log N)^2+\max(0,-\log b_N-2\alpha t)}{a-\alpha}
 \right\rceil.                                                          \tag{5}
$$
Equations (3)–(4) give $R_N=o(N)$ and $R_N\ge2$ eventually. Evaluating both signed products with these disjoint endpoint boxes then yields
$$
 \frac{|P-P_{R_N}|+|\widehat\delta-\widehat\delta_{R_N}|}
 {Z_m^2\lambda_{\min}\mathcal W(t)}
 \le \operatorname{poly}(N,\beta)\,e^{-(\log N)^2}.
$$
The needed spin Gram matrices at a given $N$ have lags at most $6+\lfloor\log\log N\rfloor$. They are integrated under that same unrestricted physical measure. The signed electric and magnetic readouts at $t$ still determine the B08 endpoint sign.

**Reconstructing the two signed products.** The same four-dimensional short-gap bound determines a sufficient degree for the [original two-history Chebyshev reconstruction][polynomial]. This directly approximates each signed product at $t$ from the values of that product on shorter gaps. Put $n=t-4$, $H=\lfloor N/2\rfloor-6$ and suppose $0<n<H$. The stride is one and the per-step tilt for each separate history is $e^M$. Choose
$$
 J_N=\min\!\left\{n,\,
 \left\lceil\sqrt{\frac{(\log N)^2+\max(0,-\log b_N-2Mn)}
                                {1/n-1/H}}\right\rceil\right\}.
$$
The product at $4+k$ uses centered neighbors through $5+k$. The anchors for each positive row are at gaps $4+j$ and $4+j+H$, $j=0,\pm1$. The fixed-mass temporal sheet estimate bounds each anchor after multiplication by the appropriate $e^{MH}$ by a polynomial in $N,\beta$. At running mass the integrated absolute two-row bound at zero tilt gives the same statement for $M=0$ on every $3\mid N$. The degree-$J_N$ direct-product reconstruction error in squared vacuum units is therefore at most
$$
 \operatorname{poly}(N,\beta)e^{-2Mn}
 \exp[-(1/n-1/H)(J_N+1)^2]
 \le \operatorname{poly}(N,\beta)\,b_N e^{-(\log N)^2}
$$
when $J_N<n$, and is zero at $J_N=n$. This follows from the positive pair-measure remainder $2n\exp[-(1/n-1/H)(J_N+1)^2]$ and the respective row constants 24 and 12. By (4), $N(1/n-1/H)\to1$ and the numerator in the square root is $o(N)$, so $J_N=o(N)$ at all three endpoint masses. If the input values $e^{2Mk}P(4+k)/Z_m^2$ and $e^{2Mk}\widehat\delta(4+k)/Z_m^2$ have absolute errors at most $b_N e^{2Mn-(\log N)^2}(3+\sqrt8)^{-J_N}$, the errors they add in Wronskian units are at most $e^{-(\log N)^2}$. Indeed the monomial coefficient absolute sum of each shifted Chebyshev polynomial at degree $j$ is $T_j(3)\le(3+\sqrt8)^j$, and the binomial coefficients of the retained Chebyshev terms are nonnegative with sum at most one. [Finite input precision bound](physical_cut_short_moments.md)

A finite signed interval can be computed without an asymptotic prefactor. For integer $J=J_N$, take the rational Chebyshev remainder
$$
 \varepsilon_{n,J,H}=\sum_{\substack{J<k\le n\\\mathrm{omitted\ degrees}}}
  \frac{2\binom{2n}{n-k}}{4^n}
  \frac{(H+k)^{H+k}(H-k)^{H-k}}{H^{2H}} .
$$
At running mass take $U$ to be twice the largest certified upper bound for the six positive scalar curves (electric, magnetic and complete in each spin) at lags 3, 4 and 5. For any such curve $X$, positivity of its transfer representation gives log convexity on the interval from short gap $s$ to $N-s$. Its reflected value at $N-s$ equals the opposite-spin curve at $s$, since the three source directions are real. Thus $X(s)+X(s+H)\le U$. At fixed positive mass one may take $U=576/m$. In the [original clover representation](../ward_ensemble/wilson_gauge.py) each color vector has norm at most $2$, since it is half the sum of four imaginary unit-quaternion parts. Each of the six Clifford blades is unitary. The full clover column on a normalized sheet therefore has norm at most 12 per external unit spin. An individual electric or magnetic column obeys the same bound. There are two external states in each spin projection. The signed vacuum is positive and the sheet inverse costs $e^{-Ms}/m$. Consequently $X(s)\le 288e^{-Ms}/m$ and $X(s)+e^{MH}X(s+H)\le U$ at the indicated anchors. With scaled short-product input errors bounded by $\epsilon_{\rm in}$, enlarge the reconstructed signed value in squared vacuum units on both sides by
$$
 e^{-2Mn}\big[qU^2\varepsilon_{n,J,H}+(3+\sqrt8)^J\epsilon_{\rm in}\big],
 \qquad q=24\text{ for }P,\quad q=12\text{ for }\widehat\delta.
$$
An interval excluding zero determines the corresponding sign at the prescribed physical cut.

[wronskian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[running]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
[massless]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md
[massive]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
[polynomial]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/short_time_reconstruction.md
