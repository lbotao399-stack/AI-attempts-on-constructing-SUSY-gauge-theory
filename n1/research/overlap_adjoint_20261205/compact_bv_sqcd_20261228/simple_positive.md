# Reflection, removal of the box and local measurements for simple groups

This concerns the **logarithmic** pure one-gluino history, with all ranks of the physical overlap retained. It does not use the limit in which interactions vanish by taking the coupling to zero first on a fixed lattice. We give the positive-form argument with complex link representations, the bounds for taking the limits, and a strengthening for arbitrary local measured histories in the period limit.

## 1. Statement and inputs

Use the hypotheses and conclusions of [Start](simple_start.md), [Flow](simple_flow.md), [Vacuum](simple_vacuum.md) and [Local columns](simple_columns.md). We write $d=\dim G$, $l=\dim L$, $m=2h^\vee$, $D_{\rm box}=3^i$ and $V_s=(D_{\rm box}/a_s)^4$. Fix the almost-everywhere terminal displacement of Vacuum, with its selected depths and increasing period exponents. Impose the further ratio and delay lower bounds below when placing the indices. The same inclusion of comparison histories in Vacuum works because there are finitely many extra requirements per ordered neighbor pair. The auxiliary conditional choices at a given index are still independent of where that index is placed.

We use the following proofs at the revision of Start with their stated hypotheses, including November sections 7–16, 48, 118–120 and 125–127. The new checks below concern their color dependence, the changed vacuum normalization and the strong convergence in section 6.

| Name | Input |
|---|---|
| Plane, heat | [Gram argument (1)–(6)](../overlap_gram_plane_dec25.md), [comparison heat sections 1–4](../overlap_gram_heat_dec25.md), [mass pair sections 1–3](../overlap_gram_pair_dec25.md) |
| Reflection | [Fixed-order comparison](../overlap_order_reflection_dec26.md), [varying-order comparison (1)–(14)](../overlap_schedule_reflection_dec26.md), [two separated reads](../overlap_gram_buffer_dec25.md) |
| Limits | [Compactness, many groups and removal of the box (1)–(11)](../overlap_schedule_limits_dec26.md), [four-axis argument](../overlap_antiperiodic_volume_dec25.md) |
| Kernel | [Full exterior density sections 1–2](../overlap_mixed_density_dec25.md), [choice of exact tree](../overlap_occupied_integrand_dec24.md) |
| Translations | [Connected scalar prescription (1)–(10)](../overlap_schedule_translations_dec26.md) |

**Conditional conclusion.** There are a further common depth subsequence and a further common period subsequence such that:

1. All finite products of the gauge-invariant local polynomial fields of Local columns converge as distributions, first at fixed period and then on four-space. Use precisely the sublist prescription there, with the optional total-derivative convention and the scalar correction in section 5 below. The limits use the massless physical integrals with the **single** vacuum division of Vacuum. A retained start $t(N)\to\infty$ of the marked operations below the bare level gives the same fixed-period limit.
2. The physical functional is normalized, graded, invariant under continuous translations and covariant under proper signed coordinate permutations with their spin lifts. It has the reflected adjoint identity and is reflection positive on every coordinate half space, for both parities and with arbitrary within-half coincidences. A joint test of $p$ positions of dimensions at most $\Delta$ can use the Schwartz seminorm
$$
      \max_{|\alpha|\le r}\sup_y(1+|y|)^{4p+2}|\partial^\alpha\Phi(y)|,
 \quad r=(D+5+\lceil\Delta\rceil)p+2,\quad
 D=\max(5,4+\lceil p\max(\Delta-4,0)\rceil).                        \tag{1}
$$
3. At each fixed finite collection of additional local measurement sites, bonds, tags and centered slots there is **strong convergence of the joint coefficient densities**, including in the second limit. In particular the result holds in total variation jointly against arbitrary bounded Borel coefficients on these arguments. Use the finite reference laws and the closure of the supports specified in section 6, without restricting to continuous link tests or factoring the reads. A single diagonal of actual finite regulators can realize both limits in this local sense. On the grid reflection planes auxiliary reads require the buffer stated below. Continuous translation of a fixed coarse auxiliary grid is not asserted.

These statements on the normalized products do not by themselves identify the supercharge, prove continuous rotation covariance, or prove that a selected renormalized field is nonzero. There is no uniformity in the rank, field dimension or number of labels.

## 2. A Gram identity with a general faithful representation

Use the physical weight $W_g$ of [Regulator section 1](regulator.md#1-a-simultaneous-admissible-measure), possibly with its smaller caps. For $u\in G$ let
$$
     \Xi(u)=(L(u)\oplus\overline{L(u)})/\sqrt{2l}
$$
in Hilbert–Schmidt space. Then $\langle\Xi(u),\Xi(v)\rangle=\operatorname{Re}\operatorname{tr}_L(u^{-1}v)/l$. At inverse coefficient $\beta\ge0$ the cut face joining two tangential links has the Gram vector
$$
     k(u)= f(u^{-1}\,\cdot\,)\ \otimes
       \bigoplus_{j\ge0}\sqrt{\beta^j/j!}\ \Xi(u)^{\otimes j}.       \tag{2}
$$
Here $f$ is the bump defining $w$, which can include every extra collar test. Indeed the inner product of the first factors is $w(u^{-1}v)$ by left translation and that of the second factors gives the exponential with the right **real** trace. For a non-self-dual $L$ the complex trace alone would give a different action. The vector has constant squared norm $w(1)e^\beta$.

Use Plane with real auxiliary mass $\mu$, heat time $u\ge0$, Wilson Hamiltonian $H$ and $B=-X^TCX/2$. The initial onsite pair vector is
$\mathcal P=e^{(a^\dagger)^T J_{\rm spin} a^\dagger/2}|0\rangle$.
For the comparison ket use $e^{\mu B}\bigwedge(e^{uH})\mathcal P$. The physical centered field-order map sends $\psi$ to $iX$. On a reflected time axis the antilinear multiplicative operator map $\Theta_p$ has $\Theta_p X=i C\gamma_4 X$ and exchanges creation and removal. These relations on four spin components tensor with the identity in the real adjoint basis. On the full word a reversing reflection gives the factor $i^k(-1)^{k(k-1)/2}=i^{k\bmod2}$ in front of $\Theta_p$ on $k$ letters, including superpositions of a common parity.

Use as positive times $1,\ldots,P$ on the even torus of length $2P$. Place the spin seam at the exit. Fix both crossing links per spatial line to identity by gauge transformations on the two distinct negative boundary rows at fixed crossing links, then use Haar invariance on all other links. The insertion as a whole is gauge invariant. The action on spin-color is $1_4\otimes\operatorname{Ad}(g)$, preserving the pair tensors and filled-plus state because it is real orthogonal on color with two copies in the filled sector. The remaining holonomy is integrated. In the two crossing channels use
$$
       R=\gamma_4\Gamma,\quad v_{0j}=(1-\gamma_4)e_j/2,\quad
                             v_{1j}=(1+\gamma_4)e_j/2.
$$
The index runs over an orthonormal basis of the corresponding boundary row with **all** $4d$ components per site. The entry channel gives $-\Gamma(1-\gamma_4)/2$, the exit channel $+\Gamma(1+\gamma_4)/2$, since the backward shift there has the seam sign. The interior terms are exchanged by $\Theta_p$ with zero extra trace, the spin trace vanishing separately on each color. This proves Plane (5).

In the layer approximation of Plane section 3 use the two channels with $\sqrt{u/k}$ on either half for $k$ layers. The identity
$[Y,Z]_q[Y',Z']_{q'}=[YY',ZZ']_{(q+q')\bmod2}$ for
$[Y,Z]_q=i^q(\Theta_pY)Z$ follows by moving the second reflected operator through the first unreflected one. The extra sign compensates the change of the power of $i$. At a single site and a single color the filled-plus pair is sent to its sum with the empty vector by $1-a_1 a_2$ and the empty minus pair to its sum with the filled pair by $1+a_3^\dagger a_4^\dagger$. The even factors commute across colors. Thus the factorization of the initial vector and the complex conjugacy of the two filled-half expectations hold in every dimension. This allows odd external parity, in which case only odd total channel count on each half survives. With (2), integration on the two interiors now gives a sum of squared norms for each layer approximation. Its error tends to zero by the uniform finite-dimensional exponential product estimate of Plane at fixed lattice. This proves positivity for the comparison **without** division. The other three antiperiodic signs occur in matched interior terms. A proper signed permutation exchanging axes gives the same proof in each direction.

## 3. Comparison with the actual massless integral

This step is needed because positivity of a different finite integral would say little about the desired products by itself. We give details of the transfer of Reflection (1)–(12).

At the top take $u=b_N$. In the paired spectral decomposition of $H$, the comparison expansion at $\mu=0$ has scalar $e^{u\operatorname{Tr}|H|/2}$ and the two same-type excitation tensors with multiplier $e^{-2u|H|}$. The proof in Heat uses one quaternionic pair at a time, for either eigenvalue sign, on the entire supported link domain. The reference is the oriented wedge of Start. The bounds of Start section 4 on the grouped powers of $1-H^2/256$ apply to the trace and the two endpoints. With the finitely many extra orders, moments and rates at index $j=J_N$, choose $511/512<q_0<q_1<q_2<1$ as in Reflection section 1. A polynomial loss in the number of blocks times $q_0^n$ is bounded by $C'_j q_1^n$. On the contour $|z|=q_2$ the multiplier $e^{-32u\sqrt{1-z}}$ gives $e^{-32u\sqrt{1-q_2}}$ in absolute value. The fixed spin-color factors may enter $C'_j$. With the identity value removed the first trace variation vanishes separately on each link by the absence of an invariant color one-form. Hence the short trace costs $C'_j u(1+b_N)^{C'_j}t_N^2$ and the long trace costs $C'_j u e^{-c'_j b_N}$. A failed test costs $C'_j u(1+b_N)^4$ in the exponent per flag. This is absorbed by the flag gain. Conjugating a change of a set $S$ by the two ordered comparison tensors costs $\exp(C'_j|S|e^{-c'_j u})$ by the endpoint sums and simplex divisors of Heat. Reduce repeated signed coordinates on the full list before that estimate. All these constants include the dimension change but are independent of the volume.

Allow **all even charges** in the auxiliary flow, including the two distinct classes $2,-2$ if $m>4$. The average of Start (3) can still be made on the regional changes of the reference wedge before the ordered heat conjugations. The conjugations themselves and the real mass source can carry nonzero charge. No reapplication of the average to remove these charged terms is allowed. The real symmetry on the same-type pairs is unchanged. At zero momentum the alternating square of one Weyl doublet is a line and the only invariant bilinear in the colors is the metric. The particle and hole coefficients are identified by the reflected real symmetry, an equality continued on the complexified trial space. This gives **one** missing real scalar, the stencil $U_s$ of Pair normalized by $h_s^{-2}$. After removing it, differentiating the projected pair identity at zero leaves a tensor in the two zero bands. Full coordinate inversion has the same spin sign on both slots and reverses the derivative. Thus its first derivative is zero. No higher invariant tensor contributes to this two-slot conclusion. The opposite-type wave and gauge tests of Flow are unaffected.

For precision put $R=L_{s+1}$, $j=J_{s+1}$ at a step and
$$
  W_s=w_s+2^{-(N-s)}x_N^{-1}S_N^{K(J_N)},\quad
  w_s=x_{s+1}^{-1/2}t_s,\qquad \lambda_s=R(h_s/h_{s+1})^2 .
$$
Use the formal next scale to define $w_N$. Choose $K(j)$ above the top residual power and the polynomial loss in the first rough step, then delay each index so $S_N^{K(J_N)}\le x_N^{1/8}$ and $w_s\le x_s^{-7/8}$. This gives $W_s\le2x_s^{-7/8}$ and $1/2\le W_{s+1}/W_s\le2$. With trial mass coefficient $|v_{s+1}|\le2W_{s+1}/R$ and the remaining arrays bounded by $2W_{s+1}$, the output before removing the pair obeys
$$
 \begin{aligned}
 \|E'_s\|+\|E'_s-v'_s U_s\|+h_{s+1}^2|z_s|+t_s^2|\Delta_s|
       &\le C_j(W_s/R+R|v_{s+1}|),\\
 |v'_s-\lambda_s v_{s+1}|&\le C_j(W_s/R+|v_{s+1}|),\\
 \|K'_s\|&\le C'_j e^{-c'_j S_{s+1}^2}.
 \end{aligned}                                                       \tag{3}
$$
Here $v'_s$ is the same-type scalar reading. The factor $\lambda_s$ is from two principal open aliases $R^{-3/2}$, the $R^4$ possible children and the change of slot weights. The remainder of this transmission costs $C_j |v_{s+1}|$ by the open comparison in Local columns. The two zeros on the complementary pair give the other gain in (3) by two endpoint differences and the reverse sum, $R^{-3/2-2}R^{5/2}=R^{-1}$. There is no contraction of two equal types. Terms with a second hit use $p_s x_{s+1}^{-1/2}$ times the distinguished cost by the enlargement of the two rooted sums of Reflection section 2. This is small by delay, as is the first rough residual by the choice of $K$. The opposite-type stencil does not change the same-type reading at principal order. Wave inversion and scalar test adjustment use Flow section 5, keeping the clipped indicator changes in the flagged list. The expansion on a flag requires $C'_j(1+b_{s+1})^{C'_j}W_s/t_s$ small, which follows from the bounds on $W_s$. These are the representation-dependent checks for (3).

Fix $v_0=0$ and use the update of Reflection (5) with the same centers and terminal displacement as the original integral. Remove $v'_s U_s$ on the same predicates, and update $v_{s+1}$ by $\lambda_s^{-1}(v_s-(v'_s-\lambda_s v_{s+1}))$. Normalize the mass trial at level $s\ge1$ by $A_{J_s}L_s/W_s$. At input radius two the mass output for $i=J_s$ has bound
$$
          16A_j/(A_i L_s)+8C_j(A_j+1)/R ,
$$
omitting the first term at $s=0$. The regular output has bound $C_j(1/R+4/A_j)$. Choose all $A_j$ first, then increase each ratio for itself and its next neighbor so both bounds are below $1/64$. For the coupling coordinate normalize by $r_s=x_s/(1+\log x_s)^{30}$. Using $t_s=x_s^{-1/2}S_s$, the sum of bounds for the changes $\Delta_s$ below a level $a$ is at most
$$
       (r_a-r_0)/256+2^{-(N-a)}x_a^{1/4}\le r_a/64
$$
after delay by Reflection (8). This uses $x_{s+1}-x_s=B_g\log R$ with $B_g>0$. The displacement of Vacuum is below $r_0/64$. Cauchy on a line from the unit ball in the radius-two trial ball gives the contraction there. The physical initialization is one solution of the corresponding physical update, with $v_s=0$ by $m\ge4$ and the discrete charge law. For the comparison the real fixed point has $\mu=v_N/h_N^2$ and positive gauge coefficient, with the same restoration of the collar shift as in Start. Only its initial conditions differ. Weighting the coordinate differences by $2^{N-s}$ costs a factor at most two for the neighboring steps, at most one in the triangular sum of gauge changes. At the top two levels use the radius bound. Thus the normed difference at level $s$ is at most $4\,2^{-(N-s)}$, including the corresponding Cauchy estimate for its wave.

The stationary data at a fixed level $t$ are the same in both constructions. Their total extracted constants may differ. Removing the respective constants bounds both exterior densities by $e^{C_t V_t}$ and their difference by $2^{-(N-t)}e^{C'_t V_t}$ by distinguishing one changed term of the absolutely bounded sums. The empty-bra integral of the physical density so compensated is at least $e^{-C_t'' V_t}$ by Vacuum (4), uniformly on the selected periods beyond their individual onsets. At fixed $t,D_{\rm box}$ the comparison denominator so compensated is positive for all sufficiently large $N$. Thus the two densities after **their own** vacuum divisions differ by at most $C_{t,D_{\rm box}}2^{-(N-t)}$ in essential supremum. This argument never divides by a fixed-link overlap.

Use exactly the physical insertion born at $t$ on both kets, with all its scalar subtractions. Its operator norm is bounded at this $t,D_{\rm box}$ by Local columns section 5. Below $t$ the change of the finite conditional operations costs the same small factor by the wave and probability estimates. The error for replacing the original marks on the physical density by those born at $t$ is at most $C_{s,D_{\rm box}} M_{s,t-1}^{-1/20}$ at the finest observation level $s<t$, by the same estimates on partitions and scalar remainders. Here $s=0$ is allowed for no observations. In total the entrywise error is bounded by
$$
     C_{t,D_{\rm box}}\,2^{-(N-t)}
           + C_{s,D_{\rm box}} M_{s,t-1}^{-1/20}.                  \tag{4}
$$

The physical label reflection within a field of $k$ spinors uses the order reversal $(-1)^{k(k-1)/2}$. Use the typewise conversion of Reflection (13)–(14) if starting in field order instead of the $X$ coordinates. For an ordered list with $b$ odd external labels the exponent coefficient $H_I$ with sources on the left gives $A_I=i^{b\bmod 2}H_I$ in field order. Its reflected word has $A_{\Theta I}=i^{b\bmod 2}\Theta_p A_I$. Equivariance follows at the raw lift by (4) of Local columns, then by uniqueness on the triangular lists, and at the scalar subtractions by the symmetric central lifts. No starting contact joins opposite strict halves. Each half keeps its full internal signs. For an auxiliary argument at level $a$ use margin $8 b_a a_a$ from both planes, with subscript $a$ here a level. Include both endpoints, all incident tests and the joint sampling neighborhoods. The next pullback obeys $8 L_{a+1}b_a-b_a\ge8b_{a+1}+2$ by the width choices. The retained physical insertions have this margin for sufficiently large $t$ since $b_t a_t\to0$. Integrate unused draws by normalization and use independence of separated choices at fixed finer arguments as in Reflection section 5. The halves use the same physical gauge integral. The comparison is therefore positive by section 2. Taking $N\to\infty$ first and then $t\to\infty$ in (4) proves positivity of every limiting physical matrix on the common grid planes.


## 4. Compactness and bounds independent of the period

At a fixed $s,D_{\rm box}$, before the scalar correction of section 5, the full exterior density for any one coefficient is bounded in essential supremum independently of $N$ beyond the onset. This is the bound of Limits (1). Use Local columns section 5 at $s$, sum up the summable scalar remainder including the finitely many pending terms at levels below $s$, and estimate the fixed coefficient by the finite sum over its partitions. The unmarked cost including division is bounded by Vacuum (4)–(5). The same proof with one changed term gives the second error of (4). It applies to odd coefficients before pairing with the empty bra.

For $s+1\to s$ the exact kernel in Kernel (3) has likelihood per link $e^{-\kappa\beta s(UQ^{-1})}/Z_{\kappa\beta}$ with Haar normalization, $0\le s(\cdot)\le2$ as in Start (1), and bounded finite alternative likelihoods on their actual tests. The centered substitution uses $e^{z_s/2}$ per letter and the fixed raw tree. At fixed levels and period this is a finite matrix kernel on the two probability spaces. The entries are bounded uniformly in $N$ and depend continuously on the two fitted numbers at fixed arguments. By selecting those numbers as in Vacuum section 5, the kernels converge in Hilbert–Schmidt norm to compact operators on $L^2$. At the next finer level the marked densities have the same fixed-level bound. Their images are therefore relatively compact in $L^2$. The fitted parameters, dimensions, weight bases, periods, test boxes and levels are countable. Diagonalize on dense sets of profiles in the needed finite orders. The multilinear bounds extend the conclusion to all smooth tests. This yields fixed-period convergence including the full exterior coordinates, also in $L^1$. By (4) these limits admit reflection at the grid planes. Arbitrary retained starts tending to infinity give the same limits by the second error in (4) applied to the two **physical** insertions.

For increasing volume a bound for one fixed list with a cost exponential in the volume is insufficient. Here are the checks for the many-group estimate of Limits sections 3–4. Tile the torus by $M^4$ cells of side $\ell=3^k/2^q$ with $1\le q\le5$ and $k\le i$, faces at $(n+1/2)a_0$, so $M=D_{\rm box}/\ell$ is an even integer. Use at most $g$ groups of at most $p$ labels per cell with dimensions at most $\Delta$, with normalized tests, margin $\delta_0>0$ and distance at least $2\delta_0$ between groups. A group may contain arbitrary coincidences. Include a level-$s$ auxiliary observation $Y_c$ in each cell with the buffer of section 3. Choose $\ell>4\max(\delta_0,8 b_s a_s)$. In this paragraph $g$ counts groups. For a level $a$ write $H_a=M_{0,a}$, and put
$$
  \delta_1=1/(40p),\qquad
  k_*=\max(\Delta-4,0)+4\delta_1,\qquad
  r'_a=r_* H_{\max(a,a_*)}^{-k_*}.
$$
Use these as label radii at the rooted norm, summing over subsets **inside** the supremum over roots. The one-group sum $g_a$ is at most $C r_* H_a^{-2\delta_1}$. Indeed at cover $n$ a nonzero test reads a point at distance $O((1+n)b_a a_a)$, giving $C_\ell(1+n)^4$ possible cells. The spare cover pays this factor. Each cell has at most $g(2^p-1)$ subsets within one group. Apply Local columns with the small exponent $\delta_1$ and use the radii for every label.

The sum $q_a$ for sets meeting multiple groups starts at zero, with no projection or starting contact between groups. With $R=L_{a+1}$ the linear cost is at most $C_j R$ by the minimum nonidentity weight three. For $u\ge2$ touched groups there are at most $2p(u-1)$ labels and the traversal lower bound is $c_0(u-1)H_a^{19/20}$ in cover units for large $a$. The bound for Limits (4) is therefore
$$
 q_a\le\sup_{u\ge2}\{R^{2 k_*p(u-1)} e^{-2c_0(u-1)H_a^{19/20}}\}
         \big[C_j R q_{a+1}+p_a(g_{a+1}+q_{a+1})^2\big]              \tag{5}
$$
when $p_a(g_{a+1}+q_{a+1})\le1/2$. The higher connected terms have been summed geometrically after a fixed enlargement of $p_a$. On each hit the sum over possibilities has already been taken in the input norms. The color factors in these costs are per local occurrence or bounded as in Local columns, without a further sum over the total number of groups.

Choose $a_*$ so large that $2 k_* p\log H_{a+1}+\log(4(1+C_j R))\le c_0 H_a^{19/20}$ above it and the exponentially small target is below $H_a^{-2\delta_1}$. This is possible by the growth bounds in Local columns. Choosing $r_*$ small enough independently of $M,N$ then gives $q_a\le C r_* e^{-c_0 H_a^{19/20}}$ for $a\ge a_*$ by induction, and $C_{a_*}r_*$ for the finitely many earlier levels. In extracting at the fixed radius $r'_{a_*}$ directly from the input at $a+1$ the additional factor at a multi-group output is at most $H_{a+1}^{2 k_*p(u-1)}$, already allowed in the inequality for $a_*$. The scalar sum of such outputs has an exponential gain even after counting sites. For sets in one group use the unevaluated Taylor remainder estimates with their own derivatives and support as in Limits section 3. The sum costs a constant per cell. The pending scalar factors below the fixed observation level use only finitely many steps.

The filled coefficient is now bounded in essential supremum by
$$
           (r'_{a_*})^{-pgM^4}\exp(CD_{\rm box}^4+C_s V_s).          \tag{6}
$$
Here we used precisely the period-uniform selection of Vacuum (4). The onset in depth is allowed to depend on the period. The product of the norms of the $Y_c$ integrates to the product of their one-cell $L^1$ norms, since it is integrated against the **reference** probabilities with the specified margins. All physical correlations are in the bounded coefficient. Since $V_s/M^4=(\ell/a_s)^4$, (6) costs $C^{M^4}$ times that product. This estimate is available at the fixed-period limits, with dimension changes confined to the base $C$.

Apply positive-half Cauchy–Schwarz successively on each coordinate circle as in Limits section 4. For clarity the two reflected assignments use the two halves of the **same** array of cells. Use alternating reflected frames for the copies, allowing the finite spin and parity signs. Rescale the slab words so that the absolute value of each constant assignment is at most one. A maximizing assignment of value greater than one with longest constant run can be reflected from an endpoint of that run, or from a half entirely in the run if it is already longer than half. Both reflected values must attain the same maximum by Cauchy–Schwarz. One run is thereby extended, a contradiction. A zero constant assignment permits arbitrarily large rescaling of that word. Thus the exponent of the filled bound per original cell is $1/M^4$. With one occupied cell, or a fixed number of them, this gives a period-independent product estimate
$$
      C\|Y\|_{L^1}\prod_i |v_i|\,\|f_i\|_{C^{D+1}}                 \tag{7}
$$
per such cell in representative coordinates. The norm on $Y$ integrates its operator norm against local reference probabilities. There is no product of normalized expectation values in this reasoning.

Take one further common period subsequence for the fitted numbers and the words on dense countable profile and local observation sets. The restrictions of the reference laws on fixed enlarged windows stabilize when the period exceeds the finite displacement and instruction ranges, by the open-word law of the coloring construction in Start. This gives fixed separable $L^1$ test spaces for the selection. A joint test at several levels is pulled to its finest observed level on the actual shared supports. Use (7) for density and the finite conditional rule for consistency under this change of level. This gives all fixed Borel measurements in the limit. Section 6 below strengthens this pointwise conclusion.

To pass to a joint test of $p$ positions, move the derivative labels to their own arguments. Apply Fourier expansion on a slightly larger box with smooth cutoffs on each position. Frequency $n$ costs at most $C(1+|n|)^{p(D+1+\lceil\Delta\rceil)}$ in (7) and the Fourier coefficient at most $C(1+|n|)^{-r}\|\Phi\|_{C^r}$. The difference in exponents is $4p+2$, giving absolute summability. For $p$ translates of a fixed cube of side $b$ take $\ell>p(b+2\delta_0+2a_0)$ in the allowed list and sufficiently large for the other margins. In each direction choose a grid offset avoiding all the enlarged intervals. There are at most $p$ occupied cells. This gives uniform bounds on translated products of boxes, by collecting all labels in each occupied cell into one group. A smooth partition of unity by integer translates now gives (1) by summing the inverse weights $(1+|n|)^{-4p-2}$. The distributional bounds here have constants depending on the fixed number and orders of fields.

## 5. Removing the grid dependence of the scalar terms

At finite cutoff let $Z$ denote the normalized even source polynomial of physical fields, $-C$ the scalar terms inserted in its exponent and $Z=e^{-C} Z^{\rm ns}$. Set $K=\log Z$, which is a finite polynomial in the nilpotent sources. Nonscalar terms of the microscopic exponent have the same transported coefficients at every site by Local columns. A signed site permutation has determinant one on the $4d$ spin-color components per site, including the seam signs. The Haar measure is invariant and the centered polynomials are equivariant at every rank. Hence $Z^{\rm ns}$ is invariant under microscopic translations. The same holds for $C$ under translations by the $a_0$ grid. Average on the microscopic sites in $[0,a_0)^4$ and call this average $P_N$. Replace the scalar subtraction $C$ in the exponent by $P_N C$. The exact identities of Translations (5) give
$$
      D_N=C-P_N C=P_N K-K,\qquad \bar Z=e^{D_N}Z=\exp(P_N K).          \tag{8}
$$
This is an identity in the **connected** coefficients. In particular it only requires bounds for the already subtracted $Z$. Use the same $e^{D_N}$ also on joint entries with $Y$ and on both sides of the change-of-start estimate. Each coefficient of $D_N$ is supported where its incident test profiles have a common point and has charge zero modulo $m$. The limits of (8) are the corresponding integrals of translates of $K$ over the cell with normalized Lebesgue measure, minus $K$ itself for $D_N$. To check convergence, all translates of a fixed tuple in that cell have a compact closure in the required profile norms. A finite net and the bounds of section 4 give uniform convergence along the tuple, at fixed period and then in the volume limit. No averaging of a discontinuous measurement is needed. The same reasoning with the stronger norms of section 6 applies to joint coefficients.

The corrected physical expressions have continuous translation symmetry by approximation with translates on their microscopic meshes. The signed root symmetries are preserved. Reflection sends each numerical subtraction to the conjugate one with the reflected labels and ordering. On strict opposite halves $e^{D_N}$ factors, since no mixed local coefficient has a common point there. At the limit its action on either half is a triangular map summing over all subwords, multiplying the removed labels by the corresponding coefficient of $e^D$ with their graded shuffle sign. Thus the new reflection form is a pullback of the old positive form, as in Translations (9). At a plane distant from the supports Hermiticity on the identity and a word gives the adjoint identity. Two parallel reflections differ by a grid translation so it holds on every common grid plane. For pure physical fields translate any coordinate reflection to a grid plane using the continuous symmetry, giving positivity and adjoint identity on all coordinate planes. The joint test extension and then Schwartz truncation preserve positivity on the respective open halves. A finite observed hierarchy still has its own grid and buffer.


## 6. Strong local convergence through the period limit

The strong assertion here is useful even for $SU(2)$. The chessboard bound initially gives weak-* convergence of the local densities in the period limit. We can improve it by using one additional **local** step. We state the argument because strong convergence at a fixed period on the full torus would not by itself imply it as the period tends to infinity.

Fix a compact test box, a finite list of physical labels with their joint test $\Phi$, and finitely many observation arguments at fixed levels no finer than $s$. Use actual links, local tags and centered letters, with local Borel coefficients as in Reflection, and one choice for each shared read. Take a finite union of the required supports. A path may repeat a link, but the link is a **single variable**. One may push forward the final finite measure by any joint Borel map, for instance to the holonomies of overlapping measured loops. This gives no Haar-density assertion for repeated outputs. In all that follows include the measured transfer choices at their sampling steps. A deterministic function of some arguments is tested as a function of those arguments and does not require a new independent reference variable.

First take the highest observed level alone, on a fixed finite set $B$ of arguments. Write $\sigma_B$ for product Haar on the distinct links with the appropriate restricted reference law on tags. For the slot polynomials use the finite ordered basis of centered words on the observed sites. Norms of these finite coordinate spaces and duals may depend on $B$. Extend to all coefficient tests by averaging them over the local gauge action at all incident sites. The unaveraged functional is already equal to that average by invariance of its physical part and gauge covariance of the exact transition. Haar averaging contracts the $L^1$ norm in invariant operator norms. Thus by (7) the local density $h_{i,s,B}(\Phi)$ after taking the cutoff limit exists in $L^\infty(\sigma_B)$ and is uniformly bounded there, also in each dual coordinate. Suppress the labels of the word. The period subsequence of section 4 gives weak-* convergence and hence weak convergence in $L^2$. For arbitrary auxiliary parities the coordinates are read by supplying the appropriate monomial of the same ordered basis. No positivity of a coefficient density is used.

Let $B^+$ be a fixed finite set at level $s+1$ containing the entire one-step dependence region of $B$, including the tests of all branches, clipping, all path endpoints, all actually sampled arguments, and the coloring restrictions. These sets fit in a larger fixed cell for sufficiently large period. The diameter of the enlargement at fixed $s$ is independent of the period. We have
$$
   h_{i,s,B}(x)=\int K_{i,B}(x,y)h_{i,s+1,B^+}(y)\,d\sigma_{B^+}(y)
             \quad \text{for a.e. }x.                               \tag{9}
$$
To see this at a cutoff, expand only the centered word of $B$ in the rows of the exact transfer. Integrate unused coarse links and draws by their unit mass conditional on the finer data. The rows of the word on $B^+$ use the **same** outcome on overlaps. Keep shared draws in the kernel before integrating intermediate choices. Physical insertions in this calculation are born at the microscopic level and pass unchanged into the finer density. This proves (9) on testing against all bounded coefficient words at finite cutoff. Use the fixed-period convergence and the continuity below to obtain (9) at the first limit. In particular no reference band or a link-dependent division of the physical state occurs in $K$.

The entries of $K_{i,B}$ are bounded by a constant depending on $s,B$ and are continuous in the two fitted numbers on a fixed compact interval at every fixed argument. More precisely there is a common Lipschitz bound in these parameters, uniform in the arguments. The only such factors are the normalized bond densities of Kernel (3) and $e^{k z_s/2}$ for the degree-$k$ substitution. Each bond density has derivative in $\beta$ equal to itself times $\kappa(\mathbb E_{\kappa\beta}s-s)$, bounded on that interval by $2\kappa e^{2\kappa\beta_{\max}}$. Its predictor uses the fixed fine arguments. The branch probabilities on finite alternatives are independent of these two numbers by November section 7.1, and the flags of the expansion are absent here. The fixed number of open rows has bounded matrix entries on all their actual arguments. These bounds persist under integration of intermediate tags. They prove convergence of $K_{i,B}$ in Hilbert–Schmidt norm, indeed in the essential supremum of the finite coordinate kernels. The statement applies also to the cutoff kernels before the first limit.

The limiting operator $K_B$ is compact on $L^2$ by the rectangle approximation of section 4. Hence
$$
 \begin{split}
  \|h_{i,s,B}-K_B h_{\infty,s+1,B^+}\|_2
     &\le\|K_{i,B}-K_B\|_{\rm HS}\|h_{i,s+1,B^+}\|_2\\
     &\quad +\|K_B(h_{i,s+1,B^+}-h_{\infty,s+1,B^+})\|_2
       \longrightarrow0 .
 \end{split}                                                       \tag{10}
$$
The first term uses the uniform bound on the enlarged region. In the second, approximate $K_B$ by a fixed finite-rank operator, use weak convergence there, then let the approximation error decrease. Uniqueness of the weak limit identifies the resulting density. Now apply (10) also at $s+1$ on $B^+$, using one more step there. Boundedness of $K_B:L^2\to L^\infty$ in (9) and uniform convergence of the kernels then give
$$
                 \|h_{i,s,B}-h_{\infty,s,B}\|_\infty\longrightarrow0 . \tag{11}
$$
The argument at fixed period uses the already strong $L^2$ convergence one level higher. It works in the same way with the corrected scalars in (8), either by finite multiplication or with the physical insertions already corrected.

For a whole finite history below $s$ enlarge $B$ at the finest level to include the successive pullbacks of *all* coarser reads. Multiply the finitely many joint kernels, leave the requested lower arguments unintegrated, and integrate out the others. Their bounds and continuity give (11) relative to the corresponding finite reference laws. Equivalently use just the $L^1$ conclusions of (10) and normalization of the finite probability transitions for convergence in total variation. Thus the convergence is uniform over the joint unit ball of bounded measurable coefficients. It even acts on the unit ball of $L^1$ in the reference coordinates of (11). This statement is only for fixed retained observations. It gives no estimate for a discontinuous measurement following the top level $N$.

**Uniformity in physical tests and an actual diagonal.** At fixed box, period and level the bound on $\Phi$ is in $C^r$ from (1). After the cutoff limit it is uniform in the sufficiently large periods for each fixed local set including its enlarged supports. In $C^r$ the compactly supported $C^{r+1}$ unit ball on a fixed box is totally bounded by Arzelà–Ascoli. Extending to its closure by continuity and taking finite nets gives convergence in (11) uniformly on this ball, in each successive limit. Enumerate the choices of integer support boxes, local finite observations in fixed coordinates, numbers of fields, dimensions and bases. Along the selected periods choose an increasing depth from the common cutoff sequence so that the first-limit error is at most $1/j$ on the first $j$ applicable balls at period number $j$. Skip a listed set only while its lifted support has not yet fit. One can equally enumerate the full boxes of arguments at consecutive levels, so that every fixed smaller observation is a marginal. The second-limit error tends to zero for each fixed ball. This constructs a single sequence of actual integrals converging for all smooth compact tests with the stated local variation property. This diagonal selection does not interchange the two limits for arbitrary cutoff rates.

## 7. Link marginals have analytic densities and full support

For a measurement of **links only at a single retained level** there is a simpler consequence with no new estimates on physical ultraviolet fields. Take $k$ distinct positive links at $s$. Leave all auxiliary draws unobserved, and test the empty bra at that level. Set $\lambda=\kappa\beta_{s+1}\ge0$ for this step. Conditional on the prediction $Q=(Q_1,\ldots,Q_k)$ the link density is
$$
      \prod_{j=1}^k k_\lambda(U_j Q_j^{-1}),\qquad
      k_\lambda(V)=e^{-\lambda s(V)}/\int_G e^{-\lambda s}\,dg .     \tag{12}
$$
This follows directly from the conditional product of November section 7.1 and the empty-bra identity. All unobserved links integrate to one. In the unmarked case the predictor law is a genuine probability even before the limits, because the original oriented overlap vacuum is nonnegative at each configuration and all transition laws are normalized probabilities. In particular, relative to product probability Haar the joint density obeys
$$
             e^{-2k\lambda}\le h(U_1,\ldots,U_k)\le e^{2k\lambda} .  \tag{13}
$$
The bounds pass to the chosen limits with the limiting $\lambda$. Thus every nonempty open cylinder at fixed resolution has strictly positive probability. In particular smearing a link observable over the measurement law does not concentrate that law on the flat connections. This statement describes the retained links with their specified nonzero block noise.

For a fixed marked product the predictor measure is generally signed or complex. It is the bounded-kernel pushforward of the enlarged finer density with empty bra, including the physical scalar corrections. Its variation is uniformly bounded in the period limit by (7), and at fixed period in the cutoff limit by section 4. The predictor probabilities and the prediction map use fixed arguments. The pushforward therefore converges in total variation by (10), also at fixed period. Formula (12) has an entire extension in the **matrix entries and independent conjugate entries** of $L(U_j)$ by writing the real trace as half the sum of the two traces. On compact sets of these variables the extension and every fixed derivative are bounded uniformly in $Q$ and in the fitted parameters at this level. Thus the marked density converges with all derivatives, uniformly on compact sets of this extension. On the real group this gives convergence of all fixed ordered link derivatives and real-analytic limiting densities. The derivative claim concerns (12) at a single measured resolution. A joint conditional law with hard choices on several levels need not have such regularity.


## 8. What the measured law determines

For every finite $\lambda>0$ in (12) the joint link law determines the entire joint law of the corresponding predictors, also in the presence of a physical marked word. This uses all matrix elements on the chosen finite set. It does not recover all fine links or the individual predictor draws. Write $\pi$ for a unitary irreducible representation of dimension $d_\pi$ and $A=L\oplus\bar L$. The central, inversion-symmetric convolution on one coordinate has scalar Fourier multiplier
$$
     c_\pi(\lambda)=
       \frac{\sum_{j\ge0}(\lambda/(2l))^j
                        [A^{\otimes j}:\pi]/(j!\,d_\pi)}
            {\sum_{j\ge0}(\lambda/(2l))^j
                        [A^{\otimes j}:1]/j!}.                     \tag{14}
$$
Here $A^{\otimes0}=1$. This follows by expanding the exponential and using character orthogonality. Absolute convergence follows from the tensor dimensions. Since $L$ is faithful the unital algebra of these tensor coefficients is self-adjoint, separates points and is uniformly dense by Stone–Weierstrass. Omitting an irrep from every power would make all its coefficients orthogonal to that dense set. Thus $c_\pi>0$. Also $c_1=1$ and $c_\pi<1$ for nontrivial $\pi$, by the positive density and unitarity. If the representation has a kernel, the coefficients with nontrivial action of that kernel are erased instead.

On $k$ distinct measured links divide each tensor Fourier coefficient by $\prod_j c_{\pi_j}(\lambda)$. The result is the corresponding coefficient of the joint predictor measure. Products of matrix elements are dense on $G^k$, and these coefficients determine any finite complex measure. The identity holds at the limits by section 7. In particular the expectation of a normalized Wilson trace on a path of $k$ distinct links is $c_\pi^k$ times that of the same trace on the predictors, either orientation on each link. For repeated links one must decompose their tensor product on **each distinct variable** before dividing. The inverse is badly conditioned at high frequency. The identification of measures is a uniqueness statement.

[block_noise.py](block_noise.py) computes rational bounds on (14) for arbitrary simple types and a direct sum $L$. If the Taylor sum ends at $b$ with $b+2>\lambda$, put
$$
       R_b=\frac{\lambda^{b+1}}{(b+1)!}\frac{1}{1-\lambda/(b+2)} .
$$
The omitted denominator is at most $R_b$ and the omitted numerator at most $R_b/d_\pi^2$ by counting dimensions. Both have nonnegative coefficients. The program multiplies the actual tensor characters as in [Jets](jets.md), and tests the common central kernel. For $\lambda=1$ with the defining links the intervals include

| $G$ | Probe | Lower | Upper |
|---|---|---:|---:|
| $SU(2)$ | adjoint | 0.039225104519 | 0.039225104520 |
| $SU(3)$ | defining | 0.060126554833 | 0.060126554834 |
| $SU(3)$ | adjoint | 0.003852148863 | 0.003852148864 |
| $G_2$ | adjoint, seven-dimensional links | 0.000801973987 | 0.000801973988 |

```sh
python3 -I -B block_noise.py A2 --link 1 0 --target 1 1 --degree 17
python3 -I -B block_noise.py G2 --link 1 0 --target 0 1 --degree 16
python3 -I -B check_block_noise.py
```

The limit for long paths when the measurement scale also changes is described in [Wilson noise on paths](noise_paths.md).
