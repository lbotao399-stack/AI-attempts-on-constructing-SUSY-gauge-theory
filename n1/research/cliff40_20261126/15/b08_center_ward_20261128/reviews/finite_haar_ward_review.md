# Finite Haar evaluation of the signed Ward products

Independent review by OpenAI Codex, scientific scope reviewer for issue 149, 29 November 2026. Fix $3\mid N$, $t=N/3$ and $\beta=4\log N$. The full gauge torus has $4N^4$ links and $6N^4$ plaquettes. The relative Ward estimates below use the [October forest mass interval](../forest_center_window.md) with its signed partition $Z_N>0$.

## Pointwise distortion

For $x=\operatorname{tr}_{\mathbf2}U_p/2$ on one plaquette put $y=\beta(1+x)\in[0,2\beta]$. Its original Wilson weight is $e^{-2\beta}e^y$. For $E_D(y)=\sum_{k=0}^{D}y^k/k!$, the ratio $e^{-y}E_D(y)$ is the probability that a Poisson variable of mean $y$ is at most $D$. The upper tail is at most $y^{D+1}/(D+1)!$, by the factorial moment. If $D=\lfloor LN\rfloor$ for fixed $L>0$, the relative loss of the product weight is at most
$$
 6N^4\,\frac{(8\log N)^{D+1}}{(D+1)!}.
$$
Taking logarithms and using $k!\ge(k/e)^k$ gives upper rate $-L$ on speed $N\log N$. At degree $39N$ the bound is $-39$. The exact finite-$N$ upper ratio of original to truncated weight is $[e^{2\beta}/E_D(2\beta)]^{6N^4}$. Each ratio increases with $y$ since $(e^{-y}E_D(y))'=-e^{-y}y^D/D!$, and the trivial fundamental links realize all upper endpoints.

For the sparse variant, attach independent Poisson labels to all plaquettes *conditional on the link configuration*. Retain labels at most $D$ with at most $N$ labels exceeding $d=\min(D,64\lceil\log N\rceil)$. For sufficiently large $N$, the probability on any one face of a label exceeding $d$ is at most $(8e\log N/d)^d\le N^{-64}$ since $\log8>2$. The probability of at least $N+1$ high faces is at most $\binom{6N^4}{N+1}N^{-64(N+1)}\le(6eN^{-61})^{N+1}$. A union bound with the preceding degree tail gives upper rate $-\min(L,61)$, uniformly over all fundamental links. At fixed links the retained Wilson weight is the original weight times this retention probability.

Write $R$ for the upper bound on the original-to-retained weight ratio. For the sparse rule its sharp value remains explicitly computable. The retention event is downward closed in every label, and Poisson variables can be coupled monotonically by independent increments. Its smallest probability is attained at the identity links. With $M=6N^4$, $b=e^{-2\beta}E_d(2\beta)$ and $h=e^{-2\beta}(E_D(2\beta)-E_d(2\beta))$,
$$
 R^{-1}=\sum_{\substack{0\le j\le N\\\mathrm{high\ face\ counts}}}
 \binom Mj h^j b^{M-j}>0,\qquad e^{-2\beta}=N^{-8}.
$$

## Original signed rows and their normalization

Use the actual oriented vacuum Pfaffian and the six complete Berezin rows $c_i,s_i,\tau_i$ before gauge integration. On the forest interval their Wilson-weighted absolute integrals divided by $Z_N$ cost at most a power of $N$, by the [fixed-degree complementary-Pfaffian bound](../sparse_center_current.md#signed-cofactors-and-normalization). The same holds for the vacuum. Multiplying by the uniform relative loss bounds each discarded integral in the same units. The retained signed partition divided by $Z_N$ tends to one with this rate and is eventually positive. Dividing each retained row by its own signed partition preserves the rate, because the unrestricted rows have polynomial absolute bounds.

The physical products are $P/Z_N^2=s_2\tau_1-s_1\tau_2$ and $\widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1$, using the integrated normalized rows. Telescoping each product costs a polynomial. Since $-\log c_2(t)/(N\log N)$ has upper limit at most $18$ throughout the forest, the sum of the absolute errors of these two products divided by $c_2(t)^2$ has upper rate $36-\min(L,61)$ for the sparse rule and $36-L$ for the dense rule. Both give $-3$ at $L=39$. Absolute gauge support is unrestricted in either rule. The actual signs and a critical mass require evaluation of the retained products with a margin. [Complete-current floor](../sharper_current_window.md) · [Original Ward products](../../b08_running_mass_20261128/inputs/condition_updated.md)

## Finite error tests

Let $\nu$ be the normalized positive retained *pure Wilson* measure and let $r$ be the ratio of the original and retained Wilson weights. Then $1\le r\le R$. For an original unintegrated Berezin row $Y$ and the oriented vacuum polynomial $B$, the physical row and its retained value are $\nu[rY]/\nu[rB]$ and $y=\nu[Y]/\nu[B]$. If $\nu[B]>0$, set $\eta=(R-1)/(R+1)$. Then $|2r/(R+1)-1|\le\eta$ and $\nu[Y-yB]=0$. Cauchy–Schwarz gives, whenever the displayed denominator is positive,
$$
 \left|\frac{\nu[rY]}{\nu[rB]}-y\right|
 \le\frac{\eta\sqrt{\nu[|Y-yB|^2]}}
              {\nu[B]-\eta\sqrt{\nu[B^2]}}.
$$
All moments in this inequality are finite retained Haar polynomial integrals. A square of a Berezin coefficient uses two independent Grassmann copies at the *same* gauge links. It only bounds the integration error.

For a real original polynomial $K$ on $j$ independent gauge histories, the sign of its exact Wilson integral equals the sign of $\nu^{\otimes j}[K]$ if
$$
 |\nu^{\otimes j}[K]|>
 \frac{R^j-1}{R^j+1}\sqrt{\nu^{\otimes j}[K^2]} .
$$
Apply the same rescaling to the product of the $j$ ratios. The unnormalized true pure-Wilson factors are positive and leave the sign unchanged. The original numerator and determinant have $j=2$; the polynomial testing the squared strict residual has $j=4$. For a complex spin frame use the real part of the complete kernel with its original reality identity. Each independent history retains its original antiperiodic fermion seam, canonical negative-action Berezin orientation and Pfaffian signs. All fundamental links, flat holonomies, charged terms of plaquette products and reverse-link quaternion conjugations are integrated. The pure-gauge probability used for moments introduces no positivity assumption on a Majorana amplitude. At fixed $N$, one can make $R\downarrow1$ by increasing both $d,D$ to infinity, for instance taking $d=D$. [Two- and four-history definitions, (2)–(6)](../../b08_integrated_certificates_20261128/integrated_tuning/weighted_haar_sign_certificates.md)

## Exact arithmetic and contraction cost

Expand the sparse positive weight by its set of high plaquettes. There are at most $\sum_{j=0}^N\binom{6N^4}{j}=\exp[O(N\log N)]$ choices. A low face contributes $E_d(y)$ and a high face $E_D(y)-E_d(y)$, with the common factor $e^{-2\beta}$ per face. Normalized Haar on each quaternion sphere has zero moment if any exponent is odd. For even powers $2r_0,\ldots,2r_3$ and their half-total $k=r_0+r_1+r_2+r_3$, its monomial moment is
$$
 \frac{\prod_{\mu=0}^3(2r_\mu-1)!!}{2^k(k+1)!},
 \qquad (-1)!!=1.
$$
Thus the retained integrals have exact polynomial coefficients at the original $\beta$ and mass, with the elementary common vacuum factor retained or canceled. A numerical comparison at the physical $\beta$ uses certified rational enclosures of $\log N$. The earlier complete finite integration theorem used a global action Taylor bound depending on the absolute coefficient majorant. The plaquette-wise positive expansion supplies the degree and the relative signal-scale rate above. [Earlier finite Haar enclosure, (6)–(10)](../../b08_actual_tuning_20261128/tuning/original_scalar_residual_certificate.md)

For a fixed high set, multiply the original nearest-neighbor Grassmann hopping and site factors, all Wilson plaquettes and the marked sources in temporal order. Expand the two clover sums into their polynomially many marked terms at their native slices, preserving the signs of the original odd insertions. Hold the periodic seam open and take each variable's Haar moment or its top Grassmann coefficient only after its last incident factor. A bounded number of neighboring temporal slices and the seam require $O(N^3)$ active gauge and fermion sites. Fermion monomials have at most a fixed number of binary occupations per site and replica. Every link meets six faces, so its quaternion degree is at most $6d+O(1)$ if it touches no high face and $6D+O(1)$ otherwise. The $O(1)$ covers each fixed number of hopping, on-site and clover occurrences or replica rows before local Grassmann integration. Thus the number of possible four-coordinate monomials per live link is $O((d+1)^4)$ or $O((D+1)^4)$, respectively. At most $4N$ distinct links touch a high face. Multiplying any two boundary tables, including Grassmann ordering signs, costs at most their size squared times a polynomial in $N$; both tables fit a fixed number of adjacent slices. The total complexity for fixed $L$ is therefore $\exp[O(N^3\log\log N)]$ arithmetic operations, including enumeration of the high sets. A fixed number of independent histories may be evaluated separately or swept in parallel with a constant increase in width and in the $O(N\log N)$ high-set count. A fixed number of squared-row Grassmann replicas at common links has the same bound. Expanding in both $m$ and $\beta$ adds a polynomial factor because their global degrees are bounded by $O(N^4)$ and $O(N^5)$, respectively. This counts arithmetic operations and supplies no cluster runtime or evaluated physical sign.

I replayed the [existing exact integration engine](../../b08_physical_conditioning_20261128/conditioning_checks/README.md). All 21 grouped checks and 8,192 source subsets passed, including its canonical orientation, singular-Pfaffian and independent-history fixtures. The engine's receipt explicitly records that the physical $N=36$ integral was unevaluated.

For a rational target $\epsilon>0$, take $K$ to be the original four-history real residual kernel with Wilson expectation having the sign of $(\epsilon/N)^2\widehat\delta^2-P^2$. At a fixed $N$ and degrees, a complete one-variable test for the sufficient mass set is
$$
 \nu^{\otimes4}[K]>0,\qquad
 \big(\nu^{\otimes4}[K]\big)^2>
 \left(\frac{R^4-1}{R^4+1}\right)^2\nu^{\otimes4}[K^2].
$$
The pure-gauge normalization is independent of $m$ and positive. Both sides are polynomials in $m$ over the computably ordered field generated by the original real algebraic constants and $\log N$. Indeed $e^{-2\beta}=N^{-8}$, and $\log N$ is transcendental for integer $N>1$ by the Hermite–Lindemann theorem. After symbolic equality is checked, rational enclosures decide the sign of each nonzero coefficient-field element. Univariate real-root isolation therefore determines all components of the sufficient set on the prescribed cap, including whether it is empty. At fixed $N$ any actual mass with a strict residual margin eventually passes as $d=D\to\infty$, by uniform convergence of the retained Wilson weights and $R\to1$. This gives no degree bound for a margin that vanishes with $N$.
