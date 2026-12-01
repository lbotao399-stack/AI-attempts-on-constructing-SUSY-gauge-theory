# Clover–gluino sources on the thermal time sheets

Issue 149, Wilson–Majorana B08/C14. Li Botao, human operator. OpenAI Codex calculation on `a87d1efd161fab79b2c9ea6154f792a6f1e34d79`. Use the original thermal Wilson measure at $m=-12/(25\beta)$ and $g^2=4/\beta=K_0/\log N$, for fixed $K_0>0$ and sufficiently large admissible $3\mid N$. Integrate the terminal gauge and fermion fields. Give the clovers their [joint October sources](joint_depth_clover_budgets.md) $J$ with the published norm $\|J\|_*$, level budgets $b_j$, and $C_*=2+6\log2$. Fix $0<c<29/100$ and $e^\alpha=1+c/\beta$ as in the [tilted undivided Majorana estimate](joint_majorana_clover_sources.md).

**One time sheet.** The positive operator controlling each external Gram row in that estimate is $\eta I/\beta+\theta W$, with constants $\eta,\theta>0$ and $W$ the covariant Wilson half-Laplacian. For every row the [scalar variational comparison](../wilson/averaged_gap/funded_spatial_row_heat_review.md) bounds its inverse quadratic form by that of the periodic scalar half-Laplacian on the sitewise lengths. Compress the scalar inverse to one fine time slice. On a spatial Fourier mode of lattice momenta $p_i$ along the three spatial axes its multiplier is
$$
 \frac1N\sum_{\substack{0\le k<N\\\mathrm{temporal\ Fourier\ modes}}}
 \frac{1}{\eta/\beta+\theta(1-\cos(2\pi k/N))+
               \theta\sum_{i\;\mathrm{spatial\ axes}}(1-\cos p_i)}.
$$
Its maximum is attained at spatial momentum zero. With $\mu=\eta/\beta$ and $\kappa=\operatorname{arcosh}(1+\mu/\theta)$ that maximum equals
$$
 \frac{\coth(N\kappa/2)}{\sqrt{\mu(\mu+2\theta)}}\le C\sqrt{\beta}.       \tag{1}
$$
Indeed the infinite-line Green function at lag $u$ is $e^{-\kappa|u|}/(\theta\sinh\kappa)$ by the one-dimensional difference equation, including its unit point source. Periodizing it gives (1), and $N\kappa\to\infty$ on the stated trajectory. For support on $q$ distinct time slices, Cauchy–Schwarz in the inverse square-root norm after splitting the vector by slice costs at most $q$ times (1). The unrestricted bound is $\beta/\eta$. The original cardinality bound also applies. Consequently a unit row supported on $S$ costs, up to a fixed constant,
$$
 \min\bigl\{\sqrt\beta,\ |S|^{1/4},\ \sqrt q\,\beta^{1/4}\bigr\} .        \tag{2}
$$
This holds for the charge-conjugate row as well. The inverse is used only for the positive auxiliary Gram factors. The original physical coefficient is its undivided alternating polynomial through every zero of the physical Pfaffian.

**Insertion of the actual clover rows.** At level $j$ let $f(x)$ be a deterministic spin test at each chosen site. Multiply the row at $x$ by the original clover–gluino map divided by $g$. This includes the electric, magnetic, complete $\chi$, and the mixing and supercurrent matrices in the [original contraction](../wilson/ward_ensemble/ward_sample.py). Each uses at most six fixed spin matrices of operator norm at most one, with the original signs. Charge, seam and unitary path factors preserve the Hilbert norms. Let $\pi_x=|f(x)|^2/\sum_{y\;\mathrm{test\ sites}}|f(y)|^2$ for a nonzero test. The squared norm of the resulting row, divided by $\|f\|_2^2$, is at most
$$
 \frac6{g^2}\sum_{x\;\mathrm{test\ sites}}\pi_x
       \sum_{d\;\mathrm{clover\ planes}}|B_{j,d}(x)|^2
 \le 3\beta\sum_{x\;\mathrm{test\ sites}}\pi_x T_{j,x}.
$$
Here $T_{j,x}$ is the sum of the 24 incident plaquette prices with multiplicity. The first inequality is Cauchy–Schwarz in the plane labels and the second is the original four-leaf bound. The deterministic bound on the row is also $12\|f\|_2/g$ since $|B_{j,d}|\le2$.

For each such row $i$ at level $j$ set $V_i=(b_j/16)\sum_{x\;\mathrm{test\ sites}}\pi_xT_{j,x}$. The coefficient of a level-$j$ plaquette in $V_i$ is at most $4b_j/16$, including repeated corners on small coarse periods. The sum of all coefficients is $24b_j/16$. For fixed fermion supports, let $d\nu$ be the positive gauge-history measure with density the supremum of the undivided absolute fine coefficient over all admissible unit rows, normalized by the physical signed vacuum. Write $D$ for its bound from the tilted estimate with row weights (2), including $e^{-\alpha t}$ for an odd number of rows on each of two temporally separated support families at distance $t$. This same prefactor applies to the inhomogeneous fine mask and the site-rotation source comparison. Thus the [budget recursion](joint_depth_clover_budgets.md) gives
$$
 \int e^{V_i}\,d\nu\le 2^{9/2}D,\qquad
 \int\left|\exp\!\left(2\sum_{j,d\;\mathrm{source\ clovers}}
                        J_{j,d}\cdot B_{j,d}/g\right)\right|\,d\nu
 \le D e^{4C_*\|J\|_*^2}.                                                 \tag{3}
$$
For $n$ clover rows, Hölder and $v^n\le n! e^v$ on $v\ge0$ give $\int\prod_{i=1}^n V_i\,d\nu\le 2^{9/2}D n!$. Cauchy–Schwarz with (3) then bounds the integral of the product of $\sqrt{V_i}$ times the absolute source exponential by $2^{9/4}D\sqrt{n!}\exp(2C_*\|J\|_*^2)$. When $b_j<1$, use instead the deterministic clover bound on that row and apply Hölder only to the other rows. Hence the cost, in addition to the corresponding bare row norms and $D$, of inserting $n\ge1$ divided clover maps is at most
$$
 2^{9/4}\sqrt{n!}\,e^{2C_*\|J\|_*^2}
       \prod_{i\;\mathrm{clover\ rows}}
               4\sqrt3\,\sqrt{\frac{\beta}{\max(1,b_{j_i})}}.              \tag{4}
$$
The factor $4\sqrt3$ covers the deterministic branch since $12/g=6\sqrt\beta$. Each undivided map restores one factor $g$. The estimate also allows unit-modulus-bounded measurable multipliers on the histories, by taking their absolute values first. Neither Hölder step normalizes by a possibly zero marked coefficient.

**Original zero-momentum Ward fit.** Take the two original **undivided** fine clover rows with spatial weights $N^{-3/2}$ at each endpoint and the fixed trace matrices of the Ward fit. Each underlying row has unit spatial norm on one slice. Equation (2) costs $\beta^{1/4}$ per row, and $b_0=\beta$ in (4). At $u=t,t\pm1$ with $t=N/3$, every projected entry of this spatially averaged contraction in the original signed-vacuum units satisfies
$$
 C e^{2C_*\|J\|_*^2}g^2\sqrt\beta\,(1+c/\beta)^{-u}
   =\frac{4C}{\sqrt\beta}e^{2C_*\|J\|_*^2}(1+c/\beta)^{-u}              \tag{5}
$$
as an upper bound on its absolute integral. The two displaced projections retain their original centered-difference weights. Two fixed sites cost $C g^2 e^{2C_*\|J\|_*^2}(1+c/\beta)^{-u}$.

The original fixed-source, summed-sink **absolute** integral also satisfies (5) with $2C_*$ replaced by $4C_*$. First discard any additional mark of modulus at most one. Given the fine field $U$, let $w(U)$ be the expectation of the modulus of the clover exponential over its actual October gauge transitions. For each point $x$ on the source sheet let $w_x(U)$ be this function of the fine field translated so that $x$ becomes the origin. The original fine gauge weight is spatially translation invariant. Thus the absolute integral with the fixed source equals the integral of $N^{-3}\sum_{x\;\mathrm{source\ sheet}}w_x|f_x|$, where $f_x$ is its undivided fine row with source at $x$ and the same spatially summed sink. Only the fine gauge field is translated in the argument of $w$. The coarse grid of the original transition need have no unit fine-translation symmetry.

Use the [pointwise phase choice](../wilson/averaged_gap/observed_temporal_ward_signs.md) to align every $w_x f_x$ before summing the source rows against their common sink. Unit phases preserve row norms. Orthogonality of distinct sites gives a pointwise upper bound which, after integration, is at most
$$
 C\int
 \left(N^{-3}\sum_{y\;\mathrm{sink\ sheet}}T_{0,y}\right)^{1/2}
 \left(N^{-3}\sum_{x\;\mathrm{source\ sheet}}w_x^2 T_{0,x}\right)^{1/2}
 \,d\nu .
$$
Here $d\nu$ is the positive comass measure for the two entire fine sheets, whose prefactor $D$ is bounded by $C\sqrt\beta\,e^{-\alpha u}$ from (2). The two factors $N^{-3/2}$ cancel exactly the spatial source average, and the finitely many external trace rows cost a constant. Equation (3) with a one-site weight gives $\int T_{0,y}\,d\nu\le C D/\beta$ and $\int T_{0,x}^2\,d\nu\le C D/\beta^2$. This comass measure is spatially translation invariant because both unit row spaces are complete sheets. Hence $\int w_x^4\,d\nu=\int w^4\,d\nu\le D\exp(16C_*\|J\|_*^2)$ by conditional Jensen and the source estimate at $4J$. Cauchy–Schwarz first on $w_x^2T_{0,x}$ and then on the two sheet factors gives $C D\,\beta^{-1}\exp(4C_*\|J\|_*^2)$ as asserted. This argument keeps the absolute value inside the gauge integral even for a prescribed source point and a spatially inhomogeneous source $J$.

At $J=0$ every term in either original two-history fit thus has absolute integral at most $C\beta^{-1}(1+c/\beta)^{-2(t-1)}$ in squared signed-vacuum units, by independence of the histories. The sign of the ordered difference and its quotient by the Ward denominator require relative estimates.

**Separated physical blocked tests.** For a canonically smeared spin test on a level-$j$ clover–gluino row use the actual Gaussian block, clover $B_{j,d}/g$ and the [grid norm and cell volumes](physical_block_smearing.md). On two disjoint descendant sets all innovation cross-pairings vanish. Each pulled-back test before the clover multiplier has norm at most $\sqrt a\,\|f_i\|_{aL_{j_i},2}$. If its descendant set occupies $q_i$ fine time slices and the two sets have periodic temporal separation $u$, (2) and (4) give the bound
$$
 C a\, e^{2C_*\|J\|_*^2}(1+c/\beta)^{-u}
 \prod_{i=1,2\;\mathrm{tests}}
   \min\{\sqrt\beta,\sqrt{q_i}\,\beta^{1/4}\}
   \sqrt{\frac{\beta}{\max(1,b_{j_i})}}\,\|f_i\|_{aL_{j_i},2}.           \tag{6}
$$
Here $a=\ell/N$ at fixed physical side $\ell$. At fixed positive physical separation $au\ge\delta>0$ and bounded source and grid norms, (6) tends to zero after multiplication by any fixed power of $N$, uniformly over the two block levels. Indeed both square-root factors per test are at most $\sqrt\beta$ and $u\log(1+c/\beta)\ge c\delta/[a(\beta+c)]$. Equation (6) uses exactly the dimensionless divided clover. Additional explicitly prescribed powers of inverse grid spacing are covered by the same separated limit.
