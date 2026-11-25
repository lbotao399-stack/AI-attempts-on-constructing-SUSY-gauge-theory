# Local total variation of the unconditioned all-antiperiodic Wilson sea

Use the original gauge integral on the cubic lattice of side $N$, $V=N^4$, with all four spin seams antiperiodic, $\beta=4\log N/K$, fixed $K>0$, and any real sea mass $m=m_N\to0$. Let $\sigma_Q$ be its normalized signed gauge marginal on internal links of a box of side $L\le\lfloor N/2\rfloor$. With total variation norm equal to the integral of the absolute density, one has
$$
 1\le\|\sigma_Q\|_{\rm TV}
     \le\exp\!\left[C L^4\left(\frac{|m|}{N^3}+|m|^{5/2}\right)\right]
                                                                   \tag{1}
$$
for large $N$. For $m\ge0$ the norm is one by accretivity. No restriction on the number of equal boxes dividing $N$ enters (1). In particular the negative part of the **unrestricted local marginal** tends to zero at arbitrary negative $m\to0$ whenever $L^4(|m|/N^3+|m|^{5/2})\to0$. At $m=-b/\beta$, fixed $b>0$, this covers $L=o(\beta^{5/8})$, including masses beyond the strict one-loop interval.

**Disseminating the sign of the marginal.** Apply the [original spatial lift](critical_mass_contractive_cofactors.md) at $d=4|m|$ for $m<0$, which is less than $1/4$ eventually. Its per-time-slice occupation bound uses the scalar periodic heat bound on the spatial covariant Laplacian; all three spatial minus signs preserve the unitary heat domination. Time is antiperiodic, so the vacuum denominator is the ordinary positive physical transfer trace. This gives
$$
 \frac{Z_{\rm abs}}{Z_{m,{\rm A}}}
   \le\exp[C N d(1+N^3d^{3/2})] .                                  \tag{2}
$$
Every bounded local gauge function with supremum at most one can be averaged over vertex gauge transformations: its integral is unchanged and its support still consists only of internal links. For a real test $f$ so obtained apply [four-axis reflection and doubling](critical_mass_all_ap_reflection.md) successively from its box. One obtains $J$ disjoint copies, $J L^4\ge V/16$, and
$$
 |\langle f\rangle_{m,{\rm A}}|^J
   \le\left|\left\langle\prod_{i\;\mathrm{reflected\ copies}} f_i
                                      \right\rangle_{m,{\rm A}}\right|
   \le Z_{\rm abs}/Z_{m,{\rm A}}.
$$
The product has modulus at most one even when the initial test is the Hahn sign of the marginal. Taking the $J$th root proves (1). Since $\sigma_Q(1)=1$, its negative part has mass $(\|\sigma_Q\|_{\rm TV}-1)/2$.

**Original even source insertions.** If a box insertion is the product of a gauge factor of modulus at most one and $2k$ local Wilson gluino rows of norms at most one, its normalized signed expectation has modulus at most
$$
 s^{-k}\exp[C L^4(d/N^3+d^{5/2})],
 \qquad d=4(|m|+s)\le1/4,\quad s>0 .                                \tag{3}
$$
The insertion must be gauge invariant after its local color contractions. A single decomposable row product may first be averaged over the gauge group, keeping a sum or an integral of such products with contractive weights. The physical graded reflection takes its rows to reversed, conjugated, reflected rows with the unitary spin and charge factors. The enlarged word contains $2kJ$ original unit rows on disjoint sites, and its absolute undivided coefficient is at most the complementary comass $F_{kJ}$ times the product of the row norms (with zero for excess degree). Multilinearity covers the gauge-averaged case with the same bound. The fieldwise lift dominates $s^{kJ}F_{kJ}$ by its positive auxiliary vacuum since $d+2s\le2(m+d)$. Its true integrated partition bound is (2) with this new $d$. Taking the root gives (3), including coincident contacts and original zeros. Real and imaginary parts can alternatively be treated using the antilinear reflection of a complex even word; all reflected upper estimates use moduli. At fixed $L$ and fixed $s<1/16$ this gives a cutoff-independent local signed estimate against every bounded local gauge test.

**The signed microscopic curvature law.** For any bounded Lipschitz function $f$ of finitely many commonly transported plaquette imaginary vectors scaled by $\sqrt\beta$, its original normalized all-antiperiodic expectation at every $m_N\to0$ converges to the three-color Maxwell expectation of [the pure spacetime curvature theorem](full_absolute_curvature_law.md). One may average the root color. Symmetrize $f$ about its site under the sixteen independent coordinate reflections, transforming its paths as well. The normalized expectation and the Maxwell expectation are unchanged, by the signed Wilson symmetries (including the real spin signs) and the symmetries of the exact Maxwell curl projector. The symmetrized scalar is an internal test of some fixed-radius neighborhood.

First take a cofinal lattice sequence on which a fixed even box side $L$ divides $N$ with even quotient; the extension below treats all periods. Within one such box let $B_L$ be the sum of the symmetrized tests at sites whose complete fixed stencil is inside a symmetric interior, divided by the number of those sites. Translation invariance gives $\langle B_L\rangle=\langle f\rangle$. Mark the box if $B_L$ exceeds its Maxwell mean by $\epsilon$, and separately if it falls below by $\epsilon$. Each indicator is invariant under box reflections. When every box is marked with one of these same signs, the full translation average differs from its Maxwell mean by at least $\epsilon/2$ for $L$ sufficiently large, since the omitted boundary fraction is $O_f(1/L)$. The pure exponential-deviation bound and the [extensive absolute-to-signed pressure estimate](critical_mass_disseminated_lift_cost.md) bound the absolute original numerator on this fully marked event divided by $Z_{m,{\rm A}}$ by $e^{-c_\epsilon V}$ for all large $N$. The estimate applies to a product of all reflected copies of the indicator multiplied by $(B_L-\mathbb E_{\rm Maxwell}f)/(2\|f\|_\infty)$, whose modulus is at most one on each box. Thus either marked contribution to the one-box signed mean deviation costs at most $2\|f\|_\infty e^{-c_\epsilon L^4}$. On the unmarked part the signed integral costs at most $\epsilon\|\sigma_Q\|_{\rm TV}$. Equation (1) tends to one for each fixed $L$, so taking $N\to\infty$, then $L\to\infty$, then $\epsilon\downarrow0$ gives the claim on common divisible refinements.

For arbitrary large $N$ fix a desired lower box size $l$ and take $J_1$ to be the largest power of two not exceeding $N/l$. With $L=\lfloor N/J_1\rfloor$ one has $l\le L\le2l$ and $0\le N-J_1L<J_1$. The fraction of the torus lost by filling a rectangle of side $J_1L$ is $O(1/l)$. Starting with an $L$-box, doubling the occupied intervals until side $J_1L$ in each direction is allowed at every step: the previously occupied side is at most $N/2$. Reflected marks cover that rectangle without gaps, its missing boundary and the omitted internal stencil together cost $O_f(1/l)$ in the global average. The previous proof applies with $J=J_1^4$, and $V/J\ge L^4\ge l^4$. Taking $l\to\infty$ after $N\to\infty$ gives the full cubic assertion. This local statement for the all-antiperiodic sea does not assume the small global sign error proved on the strict-subpole band.
