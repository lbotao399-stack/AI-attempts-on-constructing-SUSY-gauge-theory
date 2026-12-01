# Exponential bounds for the two physical Ward determinants and their mass derivatives

Wilson–Majorana B08, [Issue 107][issue], PR #268. Li Botao, human operator. OpenAI Codex, calculation and internal AI review. Take the original signed thermal theory, $3\mid N$, separation $t=N/3$, $\beta=4\log N/K$ at fixed $K>0$, and the compatible equal-box tilings of the [strict Wilson subpole theorem][subpole]. Fix $0<b<b_{\rm pole}$ and $-b/\beta\le m\le0$. Here $b_{\rm pole}=-\beta m_{\rm pole}^{(1)}$ is the original one-loop mass coefficient. Constants below depend on the fixed margin and $K$.

For the original unnormalized columns $\widehat c,\widehat\tau,\widehat s$ and thermal partition $Z_m$, let $P=\det(\widehat\tau,\widehat s)$ and $\widehat\delta=\det(\widehat c,\widehat\tau)$ in [the signed Ward fit](retained_ward_derivatives.md). The mass derivative at fixed gauge coupling of either normalized determinant obeys
$$
 \left|\partial_m^k(P/Z_m^2)\right|+
 \left|\partial_m^k(\widehat\delta/Z_m^2)\right|
 \le k!(C_bN^4)^k N^C e^{-c_b N/\beta},
 \qquad k\ge0 .
 \tag{1}
$$
The estimate is for sufficiently large compatible $N$, including the endpoints of the indicated real interval. It preserves the two independent histories. It also strengthens the separated terminal-source bound in [equation (8)](terminal_source_contact.md) to a single exponential in the separation. [Original physical projections][ward] · [November QCD Berezin transport with insertions][donor]

The [winding estimate][winding] already proves the pure exponential for all six real-mass Ward rows on this interval, with every decay coefficient below $b_{\rm pole}-b$. The [complex mass derivative theorem][complex] proves an all-orders bound with an additional $e^{-c\beta^2}$ tail. The [first separated subpole proof][previous] supplies that two-term estimate for a fixed number of fine rows. The earlier [three-circle proof][forest] gives a single exponential for fine rows and local complex mass derivatives on its funded blocking interval. We use its interpolation with the pointwise complete-source comparison at the full strict Wilson pole margin, and allow homogeneous derivative order to grow. Here the outgoing gluino is integrated with the actual normalized kernel.

## Interpolate the marked mass on each gauge history

Keep the marked boxes of the [signed comparison][subpole] fixed on this history. Its mass $H=(I+\lambda A)^{-1}A$ is diagonal, nonnegative, bounded by $c_1/\beta$, and supported on marked boxes. Write $p_{\rm lift}$ in this calculation for its **compensated** positive weight including $\det(I+\lambda A)^{1/2}$. At each site there are six charge pairs. The undivided Grassmann coefficient on fine rows $u_i$ is bounded on every field by $p_{\rm lift}$ times the product of
$$
 C_b(\|Q^{-1/2}u_i\|+\|u_i\|),\qquad Q=W+\beta^{-1} I ,
 \tag{2}
$$
where $W$ is the covariant Wilson half-Laplacian. This is the [pointwise residual estimate][residual], prior to its additional small-$K$ prepared-column argument. For a single coordinate the factor is bounded by $C_b$: the periodic scalar heat diagonal is at most $C[(1+t)^{-2}+N^{-4}]$ at heat time $t$, and integrating with $e^{-t/\beta}$ costs at most $C(1+\beta/N^4)$. Covariant heat domination holds at the original spin seams. A unit terminal mean row costs $C_b\sqrt{\beta/L}$, using $\|B\|\le L^{-1/2}$. Gauge-dependent coefficients of the clover marks are kept outside the row bound with their actual uniform norms.

Use the complex matrix
$$
 D(z,w)=D_m+(1-z)H+wI .
$$
At $z=1$ and real $w=0$ this is the physical matrix. The undivided Pfaffian and its marked readings are polynomials in $z,w$, even at a zero. For $|z|\le2$, expand relative to $D_m$ in the site charge pairs. At a marked site each mass insertion costs at most $C_b(\beta^{-1}+|w|)$ by (2); elsewhere it costs $C_b|w|$. The triangle inequality and the six-pair binomial expansion bound the vacuum throughout the disk by
$$
 p_{\rm lift}
 (1+C_b/\beta)^{6\,\#\{\rm marked\ sites\}}
 (1+C_b|w|)^{6N^4}.
 \tag{3}
$$
The constants absorb $|1-z|\le3$. The same bound times a fixed constant holds for two marked coordinate rows; repetitions are covered by the undivided Berezin expansion. Expand any full clover sum after this estimate. For two odd terminal words with disjoint cell supports, apply (2) also to their mean rows in the same expansion. The site-diagonal contact forces at least one pair of mean rows. The binomial argument of [equation (2)](terminal_source_contact.md) gives an additional factor $16v$ in (3), with $v=C_b\beta/L\le1/16$ after increasing $C_b$. This factor is independent of both degrees.

The [all-field lifted inverse][gap] obeys $\|(D_m+H)^{-1}\|\le C_b\beta$. Choose a fixed $0<r<1$ small enough that $r\|H\|\le 1/(4C_b\beta)$, and take $|w|\le r_b/N^4$ with $r_b>0$ fixed sufficiently small. On $|z|=r$ the inverse of $D(z,w)$ has norm at most $2C_b\beta$. Conjugating the four directional hops by a fine-distance weight, as in [the separated source estimate](terminal_source_contact.md), gives
$$
 \|{\bf1}_{X}D(z,w)^{-1}{\bf1}_{Y}\|
 \le 4C_b\beta e^{-c_b d/\beta}
 \tag{4}
$$
for sets at fine periodic graph distance $d$. The two diagonal masses commute with the conjugation. At this circle the vacuum has no zeros and is bounded by (3). For two fine coordinate rows its Wick coefficient therefore costs at most (3) times $4C_b\beta e^{-c_b d/\beta}$. For the two terminal odd words the normalized covariance has norm at most $1/2+v$ after increasing $C_b$; the cross entries cost at most $2v e^{-c_b d/\beta}$. The Pfaffian derivative in the cross entries gives at most $6v e^{-c_b d/\beta}$, uniformly in terminal degree, by [the uniform cross-pair calculation](terminal_source_contact.md).

Apply the three-circle theorem to the **undivided marked polynomial** at radii $r,1,2$ with $w$ fixed. The logarithmic inner weight is $\log 2/\log(2/r)>0$. The physical reading at $z=1$ therefore costs at most (3) times $C_b\beta e^{-c'_b d/\beta}$ for two fine rows, or $C_b v e^{-c'_b d/\beta}$ for the two odd terminal words. No complex lift is used as a probability, and the terminal contact has its full history dependence on both circles.

## Pay all marked boxes in the original partition

Let the box volume be $\ell^4$ with $\sqrt\beta\le\ell\le2\sqrt\beta$ and let $M_{\rm box}$ count the boxes. The [two marked types in (4)–(5)][subpole] show on the all-antiperiodic torus that the positive compensated integral with any specified $j$ boxes enforced, divided by its **original** partition, is at most
$$
 q^j(1+2q)^{M_{\rm box}-j},\qquad q=e^{-c_b\ell^4}.
$$
Indeed an enforced local flag times its own lift factor is exactly the second marked type. Expand the other boxes, paying one factor of $q$ per enforced or additional mark. The real-seam comparison is pointwise for the compensated lifted density, uniformly on every gauge event. Together with the signed partition comparisons in that theorem this costs a single common $1+C e^{-c\beta^2}$ for the physical seam.

Expand the extra weight $(1+C_b/\beta)^{6\,\#\{\rm marked\ sites\}}$ in indicators of flagged boxes. The positive integral in physical vacuum units is bounded by
$$
 (1+C e^{-c\beta^2})
 \big[1+2q+q\{(1+C_b/\beta)^{6\ell^4}-1\}\big]^{M_{\rm box}}
 \le 1+C' e^{-c'\beta^2}.
 \tag{5}
$$
Here $M_{\rm box}\le N^4=e^{K\beta}$ and $6\ell^4\log(1+C_b/\beta)\le C'_b\ell^4/\beta$. The remaining homogeneous factor of (3) is at most $e^{6C_b r_b}$.

For normalization at complex $w$, expand directly about the physical $D_m$ at $z=1$ using (2). Only terms containing a mass pair enter the difference. Hence
$$
 |Z_{m+w}-Z_m|/Z_m
 \le (Z_{\rm lift}/Z_m)\big[(1+C_b |w|)^{6N^4}-1\big]<1/2
$$
upon reducing $r_b$. This uses only the unweighted positive compensated partition estimate. Each signed reading can thus be divided by its actual $Z_{m+w}$ throughout this disk.

The fixed-clover probe and every term in each full Ward column are a pair of single-site gluino rows separated by at least $N/3-1$ in the periodic time metric. The spatial sums, both centered neighbors, gamma readers, all electric and magnetic leaves, and powers of the running coupling cost at most a fixed power of $N$. Bounded complete gauge spectators can be included before integration. Each normalized column on the disk consequently has modulus at most $N^C e^{-c_b N/\beta}$. Form the two determinants from the independently integrated columns at **that same** complex mass. Cauchy's estimate on $|w|=r_b/N^4$ gives (1). For $k\le c'_b N/(\log N)^2$ with sufficiently small $c'_b>0$ the entire right side is still at most $e^{-c''_b N/\beta}$: bound $k!\le N^k$ and absorb the fixed polynomial and $k\log(C_b N^5)$.

At $w=0$ equations (3)–(5) also bound the physical buffered reflection square of any odd terminal test by $C_bv e^{-c_b d/\beta}$ times its squared supremum blade sum, with $v=C_b\beta/L\le1/16$. Its positivity is the [joint chiral reflection transfer](buffered_averaged_reflection.md). This single exponential permits test coefficient sums with logarithm growing more slowly than $d/\beta$, when $d/\beta\to\infty$.

## Retaining the real-axis decay coefficient

On the physical cubic torus [the winding theorem][winding] proves that the absolute integrated two-row bound has exponent $-a(N/3-1)/\beta$ for every fixed $0<a<b_{\rm pole}-b$. Apply this to each factor of either determinant. The [complex mass estimate][complex] bounds each normalized row by a polynomial in $N$ on a disk of radius $(1+m)/(48N^4)$, including its true complex partition. These two results alone give the following sharper version of (1).

Let $k_N$ be any sequence of nonnegative orders with $\limsup k_N(\log N)^2/N\le\kappa<\infty$. For either original normalized determinant the uniform upper rate is
$$
 \limsup_N\ \frac{\beta}{N}
 \log\sup_{-b/\beta\le m\le0}
       |\partial_m^{k_N}(P/Z_m^2)|
 \le -\frac{2(b_{\rm pole}-b)}3+\frac{20\kappa}{K},
 \tag{6}
$$
and the same estimate holds with $\widehat\delta$ replacing $P$. The logarithm of a zero magnitude is understood as $-\infty$.

To prove this, fix the real center and take a segment of length $h=1/(512N^4)$ inside the mass interval, starting at the center and directed to the side with more room. Such a segment exists uniformly for large $N$. Rescale the mass displacement so that the segment becomes $[0,1]$. The disk of radius four then lies inside the complex mass disk above since $1+m\ge1/2$. On the segment the determinant is at most $N^C e^{-2a(N/3-1)/\beta}$. On the entire disk it is at most $N^{C'}$. The estimates are symmetric in the choice of segment direction and use the same coupling for both histories.

Off the slit $[0,1]$ in the rescaled complex coordinate $z$, the real harmonic function
$$
 g(z)=\log|2z-1+\sqrt{(2z-1)^2-1}|
$$
uses the branch with modulus greater than one. It extends to zero on the slit and satisfies $\cosh g(z)=|z|+|z-1|$. Indeed the inverse mapping of $u=2z-1+\sqrt{(2z-1)^2-1}$ gives $z=(u+1)^2/(4u)$ and $z-1=(u-1)^2/(4u)$. Hence $g\ge\operatorname{arcosh}7$ on $|z|=4$ and $g\le\operatorname{arcosh}(1+2\eta)$ on $|z|\le\eta$. Majorize the subharmonic log modulus by the log segment bound plus $g/\operatorname{arcosh}7$ times the difference of the outer and segment log bounds. This follows from the maximum principle on the slit disk, also when the determinant has zeros. For any fixed $0<\theta<1$, choose $\eta>0$ so that $\operatorname{arcosh}(1+2\eta)\le(1-\theta)\operatorname{arcosh}7$. The disk of true radius $\eta h$ retains exponent $-2\theta a(N/3-1)/\beta$ with a polynomial prefactor. Cauchy contributes at most $k_N!(512N^4/\eta)^{k_N}$. Eventually $k_N\le N$, so the limsup contribution at speed $N/\beta$ is at most $20\kappa/K$. Taking $\theta$ to one and $a$ to $b_{\rm pole}-b$ proves (6). In particular the right side stays strictly negative for $\kappa<K(b_{\rm pole}-b)/30$.

Internal AI review by OpenAI Codex's scoring reviewer identified the sharper real-mass winding result, supplied the slit-disk argument and checked the derivative-order cost. The scope reviewer checked the compensated lift, three-circle mass interpolation and all-degree odd terminal bound. The [exact finite replay](check_terminal_source_contact.py) checks the ellipse identity, endpoint geometry and constant used in (6); the estimates across cutoff and all fields are analytic.

Equation (1) bounds the absolute size of both complete fitted determinants and their mass responses in the region below the one-loop coefficient. Their ratio still requires a denominator-relative estimate on the critical history. A strict sign or a lower margin at the negative Ward endpoint does not follow.

[winding]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/subpole_winding.md
[complex]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47bf07a45261bb319df64f3a45fade773c4c2f70/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/complex_mass_derivatives.md
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md
[donor]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L67-L79
[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[previous]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_separated_sources.md
[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_separated_sources.md
[residual]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_canonical_pole_edge.md
[gap]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_gapped_comparison_seams.md
