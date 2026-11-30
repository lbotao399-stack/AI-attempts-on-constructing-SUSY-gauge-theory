# Observing the folded angle of every fundamental cycle of the October output

Issue #149, Wilson–Majorana B08.3.4. Li Botao / OpenAI Codex, input `dd62c4f6e416bdbe684e367fa32dfad441aede8e`. Use the original October $SU(2)$ gauge kernel and any fixed spanning tree of the terminal lattice graph. For each oriented positive bond outside the tree, take the loop going from the root along the tree to its tail, along the bond, and back to the root on the tree. If its fundamental half-trace is $\cos\theta$, $0\le\theta\le\pi$, observe $\arccos(\cos(2L\theta))$ for an integer $L\ge2$. These measurements are gauge invariant and unchanged by fundamental center signs. On a connected periodic four-dimensional lattice with $V_c$ sites there are $4V_c-(V_c-1)=3V_c+1$ such angles. Tree paths may overlap completely.

## One continuous angle

Condition on the incoming field, all original site and predictor tags and the outgoing links on the chosen tree. The remaining bonds retain independent translated central noise. The known left and right tree transports change each center; conjugation invariance leaves the noise law intact. For each loop write $Q$ for this conditional center and $z=\beta\,\mathrm{penalty}\ge0$ for the last step's stiffness. In irreducible dimension $k$, its character mean equals $\chi_k(Q)I_k(z)/I_1(z)$ for $z>0$. [Original kernel and its character multiplier](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/terminal_ward_sign.md)

Relative to $dv/\pi$ on $[0,\pi]$, the observed angle has continuous density

$$
1+\sum_{\substack{j\ge1\\\mathrm{cosine\ modes}}}\!
\cos(jv)\!
\left[\chi_{2Lj+1}(Q)\frac{I_{2Lj+1}(z)}{I_1(z)}
      -\chi_{2Lj-1}(Q)\frac{I_{2Lj-1}(z)}{I_1(z)}\right].
$$

Indeed $\cos(jv)=\cos(2Lj\theta)$ and $2\cos(k\theta)=\chi_{k+1}(\theta)-\chi_{k-1}(\theta)$. Cosine orthogonality identifies the coefficients in the density. Polynomials in $\cos v$ are dense in continuous functions on this interval, so these coefficients determine its law. At $z=0$ all nonconstant coefficients vanish.

Put $s=2L-2$ and $\rho=ez/(2s)$. For $0<\rho<1$, the Bessel series and $|\chi_k|\le k$ give

$$
 k\frac{I_k(z)}{I_1(z)}
 \le\frac{(z/2)^{k-1}}{(k-1)!}\le\rho^{k-1}\quad(k-1\ge s).
$$

Summing the two geometric series gives an absolute density error at most $\epsilon=(1+\rho^2)\rho^s/(1-\rho^{2L})$. This also proves the asserted uniform convergence. Take $\epsilon=0$ for $z=0$.

## Joint observations and physical integration

For $r$ chosen cycles, conditional independence gives a joint density relative to uniform product angle measure between $(1-\epsilon)^r$ and $(1+\epsilon)^r$ whenever $\epsilon<1$. These bounds hold at **every** angle vector for the continuous version obtained by averaging the conditional densities. Integrate the tags and tree bonds, then any preceding normalized October gauge steps. The bounds persist at every fine input. They also hold for the likelihood of any measurable positive-volume set of these angles divided by its uniform product volume. In particular the bound is independent of how rarely the event occurs. For an exact angle vector use this density version of the posterior.

At the unrestricted positive endpoint $m=1/2592$, put $M=\log(1+m)$, $t=N/3$, $3\mid N$, and take the physical family $g^2=K/\log N$ with fixed $K>0$. Suppose the last-step stiffness satisfies $z\le C(1+\log N)^b$ for fixed $b,C$. For any fixed $a>0$ use $L=\lceil aN/\log N\rceil$ at sufficiently large $N$. Then $s\log\rho\le-2aN+o(N)$. Since $r\le3N^4+1$, the joint likelihood divided by its uniform reference differs from one by at most $\exp[-2aN+o(N)]$. The estimate is uniform over the vectors, selected cycles, trees and earlier normalized steps. It also permits nonnegative integrable functions of the whole vector with positive uniform integral.

For the complete unaveraged physical row on one fine field, the [temporal inverse series](two_endpoint_slabs.md) at $t,t\pm1$ is bounded between the source and sink sheets by $C_m e^{-Mt}$. A point source and the full spatial sink have norm product at most $C N^{3/2}$. Thus multiplying the positive physical probability by the likelihood and renormalizing changes each entry by at most $C_m N^{3/2}e^{-Mt}\exp[-2aN+o(N)]$, including each original ordered electric/magnetic entry. No translation symmetry of the selected output is used. Write $\lambda=\min_\sigma\lambda_{\min}(G_\sigma(t))$ for the smaller of the two least eigenvalues of the unrestricted reflected spin matrices. The [positive-endpoint theorem](../reviews/positive_endpoint_frequency.md) gives $\log\lambda=-Mt+o(N)$. Consequently the row perturbations divided by $\lambda$, and the changes in either vacuum-normalized two-history product divided by $\lambda^2$, are bounded by $\exp[-2aN+o(N)]$. The product bound follows by telescoping, since each original row divided by $\lambda$ has magnitude at most $\exp[o(N)]$. Each history may use a different full observed angle vector or event.

In particular the Hermitian part of the conditioned spin matrix at $t$ stays positive definite, and the Hermitian part of its centered time derivative stays negative definite, eventually, uniformly in the observations. Apply the unobserved relative-slope limit $-\sinh M$ to each quadratic form and the perturbation estimate to the three required gaps. Observation may break time reflection, so these definiteness statements concern the Hermitian parts. The equations leave the unrestricted numerator ordering between the two spin projections open.

## Three independent noise factors in the joint density

When the terminal side is at least three the graph is simple. Each fundamental trace reduces, by cancelling the common tree path to the root under conjugation, to the character on a simple cycle. Expand the joint density, conditional on the full original tag and outgoing tree links, as the product of one plus the nonconstant Fourier series for each cycle. In a term involving a specified set of cycles, fix one nonzero mode $j$ and a character choice $d=2Lj\pm1$ on each of those cycles. The matrix average of its chord noise has already contributed $I_d(z)/I_1(z)$. Integrate next every tree bond traversed by just one of the selected simple cycles. It occurs once in one character only. The scalar matrix multiplier supplies one more $I_d/I_1$ in that same dimension, even for a reverse traversal. Remaining tree bonds and common tags can now be integrated after taking the absolute bound $|\chi_d|\le d$. No independence between the cycle holonomies has been used here.

If a selected cycle has $k$ private edges including its own chord, its summed absolute factor is at most
$$
 \frac{(1+\rho^{2k})\rho^{ks}}{1-\rho^{2Lk}}
 \le \frac{1+\rho^2}{1-\rho^{2L}}\rho^{ks}.
$$
Indeed $d(I_d/I_1)^k\le\rho^{k(d-1)}$ for $k\ge1$. A single cycle has at least three edges. For two distinct selected cycles their private edges form the symmetric difference of the two edge sets. This nonempty even-degree subgraph contains a cycle, hence has at least three edges. Each of the two selected cycles still has its own private chord. Every term of order three or higher already has at least three private chords.

Consequently, writing $B=(1+\rho^2)/(1-\rho^{2L})$, the joint density error at every fine field is at most
$$
 \left[rB+\binom r2 B^2\right]\rho^{3s}
   +\frac{(r\epsilon)^3}{6}\exp(r\epsilon).
$$
The last bound sums the binomial tail from degree three. Absolute convergence for the tree-conditional product permits the preceding termwise integrations. The earlier Markov steps preserve the pointwise bound. For $L=\lceil aN/\log N\rceil$ and the same stiffness and size conditions the upper logarithmic rate per $N$ therefore improves from $-2a$ to $-6a$, for both physical rows and normalized two-history products in their stated units. A joint observation on two histories also obeys this rate, by applying the improved bound to the two separate angle densities before integrating the joint event against their product.

The [quantitative unrestricted Gram floor](../reviews/positive_endpoint_quantitative_window.md) gives a lower sufficient frequency. With $H=\lfloor\beta^{1/2048}\rfloor$ on the positive-endpoint trajectory, take $L=\lceil aN/(H\log N)\rceil$. Then $H\log\eta/N$ has upper limit at most $-6a$ for the joint likelihood error $\eta$, since $\log H=O(\log\log N)$. The Gram floor costs $8/3$ in the same units per factor of $\lambda^{-1}$ after its bare rest exponential is removed. The upper rates for the row and two-history errors become $-6a+8/3$ and $-6a+16/3$, respectively. They are negative for $a>4/9$ and $a>8/9$, respectively.

## Sharp likelihood rate on a terminal torus of side at least four

On this graph no two neighbors of a vertex are adjacent. The following local argument improves the rate to $-8a$. For an order-one, -two or -three term in the preceding product expansion, fix the harmonics and one irreducible character on each chosen simple cycle. Choose a chord $uv$ carrying the largest dimension $d$ and write $h=d-1\ge s$. The other cycles omit that chord. Keep the edges incident on $u,v$ and on all neighbors of $u$ other than $v$. Their number is at most $1+2\cdot7+7^2=64$. Condition on all other outgoing edges and the original tags. On the retained edges the observable is a product of at most three fundamental-cycle characters, one in each selected dimension. Its supremum is at most $(h+1)^3$. Each retained link occurs at most once per character, so its Peter–Weyl components have dimensions at most $3h+1$ by the $SU(2)$ tensor product rule. Reverse traversals use dual representations with the same dimensions.

Project to fixed dimensions on the retained edges in product probability Haar. The projection commutes with left and right translations. Gauge invariance of the closed characters therefore survives at each vertex whose incident edges were retained, with all other edge values held fixed. Write $h_e=d_e-1$ for the highest weight on an edge in a nonzero component. The tensor product of the incident representations contains a scalar at each such vertex. Consequently **each incident highest weight is at most the sum of the others**. Indeed its dual must occur in the tensor product of the others, whose largest highest weight is their sum. On $uv$ the highest weight is exactly $h$, since only its selected character traverses it.

The edge $uv$, the other edges at $u$, and the other edges at $v$ are disjoint families of total weight at least $h$ each. For each neighbor $w\ne v$ of $u$, the sum over its edges other than $wu$ is at least $h_{wu}$. These last families are mutually disjoint and avoid all three previous families because a repeated edge or an edge to $v$ would form a triangle. Their total is at least the sum of $h_{wu}$ over these neighbors, hence at least $h$. Thus the retained edges have total highest weight at least $4h$.

Translated October noise integrates each fixed component with multiplier $\prod_e I_{d_e}(z)/I_1(z)$ and evaluates it at the tagged centers. If $J$ is the total highest weight, the factorial bound and the multinomial theorem give
$$
 \prod_e\frac{I_{d_e}(z)}{I_1(z)}
 \le \frac{(64z/2)^J}{J!}
 \le \left(\frac{64ez}{8h}\right)^{4h}
 \quad\text{when }64ez<8h .
$$
The projection has $L^2$ norm at most $(h+1)^3$. In a single dimension $d_e$, evaluation on the matrix-coefficient space has norm $d_e$ in probability Haar, by orthogonality of $\sqrt{d_e}$ times the unitary representation entries. Hence the number of components and the cost of evaluation together are at most $(3h+1)^{128}$. This bound is independent of tree-path length. Summing over mode assignments with maximum $h$ adds at most a cubic polynomial in $h+1$, and choosing up to three cycles adds at most $C(r+1)^3$. For $h\ge s$ and $64ez/(8s)\le1/2$ the remaining sum is bounded by a fixed polynomial in $s+1$ times $(64ez/(8s))^{4s}$, by comparison with the geometric tail in $h-s$. Terms of order four and above cost at most $(r\epsilon)^4 e^{r\epsilon}/24$ by conditional independence given the tree. Both bounds have upper logarithmic rate $-8a$ under the preceding frequency choices. On this torus the smaller frequency therefore suffices for relative row and product stability when $a>1/3$ and $a>2/3$, respectively. [Independent proof by one local Haar integral](../reviews/terminal_cycle_angles_scope.md)

The constant in the ordinary $N^{-1}$ logarithmic likelihood rate is attained for a single October step. Include three edges of an elementary square in the tree and use the identity incoming fine field, whose positively weighted predictions are flat. [Flat October rows](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/local_noise_information.md) The marginal density of that folded square has first cosine coefficient
$$
 (2L+1)\left(\frac{I_{2L+1}(z)}{I_1(z)}\right)^4
 -(2L-1)\left(\frac{I_{2L-1}(z)}{I_1(z)}\right)^4 .
$$
For fixed $z>0$, the ratio $I_{d+2}/I_d$ is at most $(z/2)^2/[(d+1)(d+2)]$ by the positive series, and $I_d(z)\ge(z/2)^d/d!$. With $L=\lceil aN/\log N\rceil$ these bounds and $\log(d!)=d\log d-d+O(\log(d+1))$ give logarithmic rate exactly $-8a$ for the modulus of the coefficient. The joint density error in supremum norm is at least half that modulus by taking the expectation of the single cosine. This lower bound concerns the October likelihood on the flat incoming field. The physical source error has the upper bound above.

## Joint readings across the October history

At each retained step let $n$ be its outgoing torus side and $g=\min(n,4)$. On side two, fundamental cycles have at least two distinct edges, counting parallel bonds separately. The linear term gains two noise factors; terms of order at least two cost at most $(r\epsilon)^2 e^{r\epsilon}/2$. On side one use the one-chord bound. Combined with the preceding two proofs, the likelihood on each side has upper logarithmic rate $-2ga$ for folding order $\lceil aN/\log N\rceil$. This also covers the period-three winding triangles. Each length-$g$ winding loop on sides one, two and three can be made fundamental by including its first $g-1$ edges in the tree. At identity fine input its one-step leading coefficient has the same formula as the square with fourth powers replaced by powers $g$.

Now observe all $3n^4+1$ cycle angles at each retained level, with folding order $\lceil4aN/(g\log N)\rceil$ and a common polynomial-logarithmic upper bound on the last-link stiffness at the different levels. The bound is uniform conditional on the whole previous gauge history. Averages over histories having a given previous angle record preserve both likelihood bounds. Applying this statement successively gives a density relative to the product uniform angle law between the products of the respective lower and upper one-step bounds, almost everywhere. The trees may also be selected measurably from earlier observations. At most $\log_3 N$ nontrivial blocking steps occur, hence the full-record likelihood error still has upper logarithmic rate $-8a$ per $N$. Any measurable positive-volume joint event has the same relative bound, even when its selections at different scales do not factor. The unrestricted positive-endpoint row and product conclusions at $t=N/3$ apply to the resulting observations. This argument uses the original normalized transition at every observed scale.

## The two period-45 mass tests under continuous observation

On the period-45 hot field use the full translation average or the fixed [origin-43 weighting](likelihood_support.md). Take a terminal lattice of side at most 15 and
$$
L\ge\max(24,1+\lceil23z\rceil).
$$
Then $r\le151876$, $s\ge46$, $\rho\le3/92$ and $2r\epsilon<2^{-208}$. Since $r\epsilon<1/2$, the joint density differs from one by at most $2r\epsilon$, using Bernoulli's inequality and $e^x-1\le2x$ on this interval. This holds at every observed vector, with no change in the source mass or Wilson gauge weight.

On each translated tube the uniform inverse bound is 128 on $|m|\le9/256$. The absolute unaveraged point-source row $X$ and its mass derivative are bounded by $2^{26}$ and $2^{34}$ respectively, using the clover norm product $576\cdot45^{3/2}$ and one or two inverse factors. The absolute log-Pfaffian mass derivative is at most $6\cdot45^4\cdot128<2^{32}$. The time weighting is mass independent. If $\eta$ bounds the likelihood's distance from one, $\eta\le2^{-208}$, subtraction of normalized means changes a row by at most $4\eta\,2^{26}$. Its derivative is the mean of $X'$ plus the covariance of $X$ with the log-Pfaffian derivative. Subtraction changes this by at most $4\eta(2^{34}+3\cdot2^{26}2^{32})<2^{63}\eta$. The absolute row derivative under either probability is below $2^{60}$. Telescoping the two terms of either independent-history product therefore gives absolute changes less than $2^{57}\eta$ in value and $2^{94}\eta$ in bare-mass derivative.

The [uniform-time law](running_hot_orbit_mass.md) consequently still has positive numerator and negative determinant on $|m|\le9/256$. Under the 43-biased law the numerator still changes from negative at zero to positive at $1/20000$, its derivative is strictly positive on $|m|\le1/2592$, and the determinant is strictly negative there. Thus the unique simple zero on the latter cap persists even after both histories specify all 151876 folded cycle angles independently. All finite sign statements in this paragraph retain their respective tube restrictions.

[Exact class identities and finite error budgets](check_terminal_cycle_angles.py) · [Independent scope review](../reviews/terminal_cycle_angles_scope.md)
