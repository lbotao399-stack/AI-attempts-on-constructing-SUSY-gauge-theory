# Total center area needed for the complete separated current

Wilson–Majorana B08.3, Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149). Li Botao, human operator. OpenAI Codex, calculation. Use the original torus, $3\mid N$, $g_N^2=K_0/\log N$, $\beta=4/g_N^2$, and the signed [October forest interval](forest_center_window.md)
$$
 \max(-1/2592,-3g_N^2/25)\le m\le1/2592.
$$
At the prescribed $K_0=1$ retain all adjoint fields, all flat lifts, and all periodic plaquette signatures differing from a Wilson-maximizing periodic signature on at most $206N$ faces in total. Use the full original Wilson factor and oriented Majorana weight of every retained configuration. The resulting normalized electric–magnetic Gram form at $t=N/3$ has vanishing relative error, uniformly for all complex source directions:
$$
 \limsup_{N\to\infty}\frac{1}{N\log N}
 \log\sup_{m,\,v\ne0}
 \frac{|v^\dagger(G_{\rm retained}(N/3)-G(N/3))v|}
      {v^\dagger G(N/3)v}\le -1.                                         \tag{1}
$$
Here $G$ is the original two-source Gram matrix in the [separated-current theorem](electric_magnetic_gram.md). The retained form uses the same clovers, signed cofactors, spatial sums and spin readouts. In particular it includes both interference terms. For just the original full current $\chi^E+\chi^B$, $172N$ faces suffice and the right side is $-2$.

## Actual energy and the number of possible disagreements

At each adjoint field choose a periodic lift maximizing the sum of the fundamental plaquette half-traces. Flat signs leave the maximizing plaquette signature unchanged. Ties between different signatures occur on a Haar null set: for each nonempty exact difference $D$, the sum of the half-traces of a fundamental field over $D$ is real analytic and equals $|D|$ at the identity. The fundamental configuration space is connected and the number of possible differences is finite at fixed $N$. The same conclusion holds after pushforward to the adjoint base by summing over all finite lifts. The retained event thus preserves translations and vertex gauge invariance up to null sets.

For an original field $U$ let $D$ be its disagreement with this maximizing signature. On $D$ the two half-traces have opposite signs, and every other half-trace agrees. The difference of the maximizing sum and the actual sum is $-2\sum_{f\in D}\operatorname{tr}_2U_f/2\ge0$. Therefore the original Wilson price obeys
$$
 E_U(D)=\sum_{f\in D}\big(1-\operatorname{tr}_2U_f/2\big)\ge |D|.       \tag{2}
$$
The whole $D$ is exact. Its connected dual components, with faces adjacent along a dual edge, are closed separately and have at least six faces each. Nontrivial winding components satisfy the same lower bound. [Component geometry](reviews/canonical_adjoint_lift.md) · [Six-face minimum](reviews/center_surface_price.md)

For total area $k$, choose a canonical root of each component and order these distinct roots using a fixed order of all $6N^4$ faces. With $h$ components there are at most $\binom{6N^4}{h}$ root sets. The ordered component sizes have at most $2^{k-1}$ compositions, and the rooted connected shapes at most $80^k$ choices altogether. For $1\le h\le k/6$ and $k\le6N^4$, the standard bound $(6eN^4/h)^h$ for the binomial is increasing in $h$. Summing over $h$ gives at most
$$
 C^k(36eN^4/k)^{k/6}
$$
possible disagreements. At $k\ge LN$ for fixed $L>0$, this is at most $(C_L N^{1/2})^k$. The factor $1/2$ in its logarithmic rate uses the unordered choice of distinct roots.

## Signed cofactors and normalization

For every fixed number $2l$ of deleted fermion coordinates write $P_{m,I}$ for the corresponding complementary Pfaffian and $Z_m$ for the original positive thermal partition. Fix $0<\gamma<1$. The forest comparison with a partial tilt on a *prescribed* set $S$ gives
$$
 \frac{1}{Z_m}\int W|P_{m,I}|\,\mathbf1_{\{E_U(S)\ge|S|\}}\,dH
 \le C_{\gamma,l}(1+\beta)^l
       \big[C_\gamma(1+\log N)^6 e^{-\gamma\beta}\big]^{|S|}.
$$
Here $W\,dH$ denotes the original Wilson weight and product Haar measure. Apply this inequality after enumerating deterministic candidates for $D$ in (2). For $4/K_0>1/2$, take $\gamma$ sufficiently close to one so the bound summed over $k> LN$ is a convergent geometric tail at large $N$. Taking the cutoff limit before $\gamma\uparrow1$ yields
$$
 \limsup_{N\to\infty}\frac{1}{N\log N}
 \log\sup_{m,I}\frac1{Z_m}
 \int W|P_{m,I}|\,\mathbf1_{\{|D|>LN\}}\,dH
 \le -L(4/K_0-1/2).                                                      \tag{3}
$$
The estimate applies to the vacuum as $l=0$. The restricted signed partition divided by $Z_m$ thus tends to one and is eventually positive. Every entry of the source matrix uses polynomially many bounded clover coefficients multiplying one fixed-degree cofactor. The untilted bound also bounds the unrestricted absolute normalized rows by a polynomial in $N$. These facts control both omission and division by the retained partition at the rate in (3).

The [uniform Gram bound](electric_magnetic_gram.md) gives at $t=N/3$ a lower logarithmic rate $-720$ in units of $N\log N$ for its least eigenvalue. Thus (3) with $K_0=1$ and $L=206$ gives $720-206(4-1/2)=-1$ in (1). The [complete current alone](reviews/complete_commutator_propagation.md) costs $600$ in these units, giving $600-172(4-1/2)=-2$. Every real physical contraction of a Hermitian matrix is stable under Hermitian symmetrization of its estimator. The Ward numerator additionally contains centered mixed insertions with their own signed orientation.

On an adjoint fiber with a supplied maximizing signature there are at most $\exp(C_L N\log N)$ relative signatures of total area at most $LN$. This follows already by choosing at most $LN$ among $6N^4$ faces. One can enumerate these subsets, test exactness, and include their common flat-lift multiplicity. The bound counts the post-maximization fiber sum. Finding the maximizing signature and performing the full adjoint integral are additional operations.

## Prescribed observations of the October gauge output

On an admitted fitted October history, prescribe any word of edge-disjoint terminal plaquette class bits on a terminal lattice with at most $N^4$ sites. Use the [recovered original terminal-noise bound](reviews/october_class_bits.md). Increase the base frequency $\lceil8+2z+40\log_2 N\rceil$, where $z$ is the actual final stiffness, by $\lceil100N\log_2N\rceil$. Uniformly at every fine input and after the shared tag average, the word likelihood divided by its fair-word probability then differs from one by at most $\exp[-800N\log N]$ for all sufficiently large $N$. Conditioning uses that likelihood on the same fine field as the source, averaging over every flat lift when only a plaquette signature is specified. Its perturbation of the full vacuum and each normalized source row costs at most a polynomial times this error by the untilted absolute cofactor bound. The retained signed mass stays positive by (3). The original word-conditioned quadratic form differs relatively from the unobserved one at rate at most $-800+720=-80$. Equation (1) consequently also holds after the word observation, in units of its original word-conditioned form (or the real part if the observation breaks reflection symmetry). Signed positivity here follows for that real part from the relative comparison. Ordinary marginalization of the October gauge outputs is exact.

## Error on arbitrary observed histories

There is an averaged estimate for arbitrary observations, including low frequencies. Fix a mass in the forest interval and $K_0=1$. Draw the actual fine field from its absolute vacuum probability $W|\operatorname{Pf}_m|\,dH/Z_{\rm abs}$ and evolve it with the recovered October transitions. Let $\mathcal F_j$ reveal successively the recorded scales, from coarse to fine. Each prefix may include arbitrary measurable functions of its fields. Write $s_N=N\log N$. Uniformly in the mass, outside an event of probability at most $C e^{-c\beta^2}+\exp[(-1/6+o(1))s_N]$, the original and retained conditional signed vacua are positive in absolute-vacuum units. At every prefix the difference of their normalized conditional current matrices, divided by the **unconditional** $\lambda_{\min}(G(N/3))$, is at most $\exp[(-1/3+o(1))s_N]$.

Indeed, let $H$ be the incoming matrix of the four original electric–magnetic pair readouts in absolute-vacuum units, i.e. their cofactor numerators divided configurationwise by $|\operatorname{Pf}_m|$. Values on its zero set are immaterial. At every mass in the cap the Pfaffian is a real analytic function of the links and is nonzero at the flat antiperiodic field. The only free zero at spatial momentum zero would require temporal momentum zero or a mass outside the cap. Thus its zeros have Haar measure zero. Write $B=\operatorname{sgn}\operatorname{Pf}_m$ and $D_{\rm bad}=\{|D|>206N\}$. The signed forest comparison gives $Z_m/Z_{\rm abs}=1+O(e^{-c\beta^2})$, hence $\Pr(B<0)\le C e^{-c\beta^2}$. The absolute cofactor estimate and (3) give
$$
 \mathbb E\|H\|\le N^C,\qquad
 \mathbb E\big[(1+\|H\|)\mathbf1_{D_{\rm bad}}\big]
 \le \exp[(-721+o(1))s_N].
$$
For any nonnegative integrable $X$ and threshold $b>0$, $\Pr(\max_j\mathbb E[X\mid\mathcal F_j]>b)\le\mathbb EX/b$. To verify this, split the event by its first crossing. On each disjoint crossing event $A_j\in\mathcal F_j$, $b\Pr(A_j)\le\mathbb E[X\mathbf1_{A_j}]$. There is no depth factor. Apply this inequality to the following four fine variables:
$$
\begin{array}{c|c}
 X & b\\ \hline
 \mathbf1_{\{B<0\}} & 1/8\\
 \|H\|\mathbf1_{D_{\rm bad}} & \exp[-(720+1/3)s_N]\\
 \mathbf1_{D_{\rm bad}} & \exp[-(720+2/3)s_N]\\
 \|H\| & \exp[s_N/6].
\end{array}
$$
Off the union of the crossing events, each original conditional signed vacuum $\mathbb E[B\mid\mathcal F_j]$ is at least $3/4$, and the corresponding retained vacuum is eventually at least $1/2$. The conditional source numerator loses at most the second threshold, the change in vacuum is at most the third, and the conditional source norm is at most the fourth. Dividing the two actual conditional numerators by their own signed vacua therefore costs at most a constant times the second threshold plus the product of the last two. Division by the unconditional Gram floor costs $\exp[(720+o(1))s_N]$. This proves the stated two estimates for all prefixes at once. In the exact conditional expectations the original October kernel averages each observation over the full retained set of flat link holonomies. A specific conditional quadratic form can have smaller magnitude than its unobserved counterpart.

The [Lean theorem](OctoberObservedCurrent.lean) checks the one-step observation inequality for the original October kernel. For a measurable event where the coarse norm discrepancy dominates $a$ times the pushed reference density, it bounds $a$ times the coarse reference mass by the fine integrated norm discrepancy. The [build receipt](observed_current_receipt.json) records identical objects from the clean-source and release library environments. The lattice estimates, the first-crossing argument over the history and the signed normalization are analytic inputs and deductions in this note. [Independent total-area review](reviews/sparse_center_current.md)

The [sharper transfer-window estimate](sharper_current_window.md) reduces the sufficient total areas to $10N$ for every complex Gram direction, $6N$ for the complete selfcorrelation, and $11N$ for additive errors in both Ward polynomials measured in units of the squared complete selfcorrelation.
