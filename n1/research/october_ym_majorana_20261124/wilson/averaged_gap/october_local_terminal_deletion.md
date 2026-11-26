# Deleting the affected terminal cells in the October history

This calculation uses the ratio-three specialization of the October kernel. The [funded-calendar calculation](funded_october_clamped_sources.md) uses the published sequence of odd factors.

Use the physical kernels, the matrices $Q_L,c_L$, the clamped fine Pfaffian, and the [bare curvature window](../ward_ensemble/bare_wilson_plaquette_gap.md) of the [late-step comparison](late_october_signed_history.md). The terminal gauge field is integrated, the terminal fermion is set to zero, and the true terminal Gaussian determinant is retained. Suppose the ratio-three October kernels used in this sequence have uniformly bounded patch radii in their own input lattice units and satisfy the published measurable branch hypotheses. Outgoing stiffnesses can vary. Let $g=c_*/[2(1+\beta)]$, $\beta=4\log N/K$, $K>0$, and $m\ge-g$. For a fixed sufficiently large constant $C$ depending on the patch bound, suppose
$$
 L^4\ge C\log(2+\beta),\qquad L=3^j.
$$
For every such depth, with unrestricted terminal volume, the negative sign probability in the actual absolute clamped history is at most $e^{-c\beta^2}$ for sufficiently large $N$. With $2q$ fine source rows the integral of the entire bare-row comass in the clamped history, divided by its one signed vacuum integral, is at most $g^{-q}(1+C'e^{-c\beta^2})$, uniformly in $q$. The constants and onset are independent of the depth. These statements concern an integrated final gauge field and the physical original source insertions in the clamped integral.

**A common local sampling of the original gauge kernels.** Sample one independent uniform number per coarse site to choose its frame tag by cumulative probabilities in a fixed ordering of the finite set, given the input fine configuration. Similarly at each bond choose its predictor tag given the endpoint frames and the connector. Multiply the resulting prediction on the left by independent noise of the original normalized density. Use new independent choices at every scale. This realizes precisely the [published likelihood, connector and noise][step], including shared endpoint tags and every repeated use of an edge. At fixed values of all these auxiliary random variables, changing the input inside a box changes only outputs whose finite input neighborhoods meet it. No differentiability of the selectors is used. Take a common finite bound on the input radius needed for an output link, including both frame patches and straight connectors, and enlarge it by a fixed amount to include an entire centered ratio-three fermion cell.

In particular, if changes to the original fine links have coordinate-box side at most $2B+2$, the affected coarse sites or links after $i$ steps lie in a projected coordinate box of side at most $C_0(1+B/3^i)$. Indeed replacing a side length by its quotient by three plus a fixed constant at each step gives this bound by a geometric sum. The argument applies on periodic lifts and then by projection to the torus. It also applies to changed *rows* of $Q_{3^i}$ and to the site blocks of $c_{3^i}$ by induction: a row contains only its own centered children, their earlier rows and its locally determined transports. The previous contact blocks have disjoint supports by site, so $c_{3L}=I/3+Q_{j+1}c_LQ_{j+1}^\dagger/3$ remains site diagonal. For the chosen fine rectangle retain a deterministic set of final sites containing this projected box. Writing $r_B$ for six times its size gives
$$
r_B\le C_1(1+B/L)^4 .
$$
Every terminal penalty row and terminal determinant factor outside this set is independent of the fine links being changed at fixed auxiliary randomness and exterior fine links.

**Comparison on one rectangle.** Use the original bare partition into fine rectangles of sides in $[B,2B]$, $B=\lfloor\sqrt{1+\beta}\rfloor$. Denote a defect of this particular rectangle by $E_B$: at least half of its disjoint two-plaquette corner tests fail the threshold $h=\eta/\sqrt{1+\beta}$ of the bare proof. Put $p_B=4^{-B^4/81}$. Let $F_q^{\rm all}$ be the fine-source comass after adding the complete terminal penalty to $D_W(m)$ and $F_q^{\rm out}$ the same tensor norm after omitting only the chosen final sites' penalty. The factor $\det(c_L)^{1/2}$ is kept separately. Write it as $d_{\rm out}d_{\rm in}$ over the complement and the chosen final sites. The latter factor lies in $[3^{-r_B},2^{-r_B}]$ pointwise.

At fixed sampling variables and exterior links, the undeleted part of the terminal penalty in $F_q^{\rm out}$ is independent of all tested fine links in the rectangle. The tensor is therefore a polynomial of degree at most 24 in each private link, under the original one-link Wilson exponential tilt. Adding a fixed matrix changes none of the varying Wilson entries in a Pfaffian matching. The [conditional tube estimate and rectangle count](../ward_ensemble/bare_wilson_plaquette_gap.md) apply verbatim with this fixed matrix at every source order, including zero conditional polynomials. Denote integration over the Wilson gauge weight and all independent sampling variables by $\int$. Uniformly for all orders $s$ one has
$$
\int_{E_B} d_{\rm out} F_s^{\rm out}
   \le p_B\int d_{\rm out} F_s^{\rm out}.
$$
Write $I_q=\int d_{\rm in}d_{\rm out} F_q^{\rm all}$. At every fixed history, expanding the deleted charge pairs in the Berezin polynomial as in the [late-step estimate](late_october_signed_history.md) bounds $F_q^{\rm all}$ by
$$
\sum_{k=0}^{r_B}\binom{r_B}{k}(3/L)^k F_{q+k}^{\rm out}.
$$
Conversely the identical bound with the two comasses exchanged holds by inserting the *negative* of those same pairs. Both expansions estimate the full comass on arbitrary orthonormal fine-source frames and extend by zero above the top degree. No quotient of pointwise Pfaffians enters. Apply the forward expansion, bound $d_{\rm in}\le2^{-r_B}$, apply the rectangle estimate for each term, use the reverse expansion, and restore $d_{\rm in}\ge3^{-r_B}$. This gives
$$
\int_{E_B}d_{\rm in}d_{\rm out}F_q^{\rm all}
\le p_B(3/2)^{r_B}
\sum_{k=0}^{2r_B}\binom{2r_B}{k}(3/L)^k I_{q+k}.                   \tag{1}
$$

**Uniform control of all orders.** In each fixed finite system form the maximum of $g^q I_q$ over the finitely many orders; denote it by $M$. It is finite by compactness and boundedness of the kernels and finite polynomials. Summing (1) over at most $N^4$ rectangles bounds the full defect integral at order $q$ by $\lambda g^{-q}M$, where
$$
\lambda=N^4 p_B (3/2)^{r_*}(1+3/(Lg))^{2r_*},\qquad
r_* = \lceil C_1(1+B/L)^4\rceil .
$$
Outside that union the Hermitian part of the bare $D_W(m)$ is at least $gI$. The positive terminal penalty preserves the lower bound and the normalized orientation, so $F_q^{\rm all}\le g^{-q}F_0^{\rm all}$ there. Taking the maximum in $g^q I_q\le I_0+\lambda M$ gives $M\le I_0/(1-\lambda)$. The vacuum integral $I_0$ is positive since the original bare good set has positive measure and the clamped vacuum there is positive for all histories. The negative clamped fraction is at most $\lambda/(1-\lambda)$. Its signed partition is therefore at least $I_0[1-2\lambda/(1-\lambda)]$. If $\lambda<1/3$, the integral of every original $2q$-row comass divided by this partition is at most $g^{-q}/(1-3\lambda)$.

Finally $\log p_B=-(\log 4)B^4/81$, $4\log N=K\beta$, and $\log(1+3/(Lg))\le C_2\log(2+\beta)$. The positive terms involving $r_*$ are at most $C_3[1+B^4/L^4]\log(2+\beta)$. Taking the constant in $L^4\ge C\log(2+\beta)$ sufficiently large leaves $\lambda\le e^{-c\beta^2}$, as asserted. This compares genuine signed scalar and source integrals across all depths in the stated range. A separated Ward numerator with a nondegenerate denominator on the critical mass trajectory still requires its own estimate.

[step]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L75

[Independent AI scope review](october_terminal_deletion_review.md)
