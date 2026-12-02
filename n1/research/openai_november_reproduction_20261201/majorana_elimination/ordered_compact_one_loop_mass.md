# The positive quadratic coupling coefficient of the original Ward mass

Wilson–Majorana B08, [#107][issue], input [2540f415][input]. Human operator Li Botao. Calculation by OpenAI Codex. The [massive-QCD marker][qcd] includes the original gauge density, and the [chiral SU(5) reading][su5] uses the same partition as its marked integral. We keep the full Wilson gauge action, one adjoint Majorana field with the thermal seam, both clovers, both spin projections and the two independently integrated factors in each determinant.

Let $N$ be an admitted period and $g$ the bare coupling. At fixed $N$, subtract the complete rational logarithmic and first fractional terms from the measured Ward mass as prescribed in [equation (3) of the central calculation][residue]. Denote the resulting coefficient of $g^2$ by the left side of that equation. On the full ordered physical window $|m|\le M/N$, uniformly for each fixed finite $M$,
$$
 \lim_{g\downarrow0}
 \frac{\mathfrak m_N(m,g)-N^{-1}\mathscr R(c^0+B/L)
     -g(NL)^{-1}D\mathscr R_{c^0+B/L}[D]}{g^2}
 =\alpha_*+O_M\!\left(\frac{(1+\log N)^2}{N}\right),
 \qquad L=\log(8N^4/g^2).
 \tag{1}
$$
Here $\mathscr R$ is the scaled Ward determinant ratio, $c^0,B,D$ are its original raw-row coefficients from [the central calculation][residue], and $\alpha_*=2G_0+4I_W$ in the [transverse Wilson Schur normalization][schur], with $0.640400240<\alpha_*<0.664033434$. The order of limits is part of (1).

## Match the two external clover covariances

In the additive central Coulomb chart use the source's expansion of each original clover about the constant quaternion links $p$ in the mean-zero Gaussian field $gv$:
$$
 F(p,gv)=F_{\rm T}(p)+gL_p(v)+g^2Q_p(v,v)+O_N(g^3).
$$
The central normal integral gives the three terms $a_4(0)$, the quartic differential of $a_2(p)$, and the harmonic octic differential of $J_0p_O$, with the original factors $1,1/(8N^4),1/(8N^4)^2$ in [equation (2)][residue]. On the smaller window $|m|\le M/N^4$, the last term contributes $O_M(N^{-2})$ by [the complete harmonic projection][harmonic]. We give the bound needed on the larger window below.

Multiply all raw rows and the vacuum by $1-kg^2$, where $k$ is the first ordinary vacuum Gaussian correction divided by the leading vacuum at the center. Homogeneity of the quotient cancels this factor exactly. In $a_4(0)$ this removes $k a_2(0)$ and leaves the connected nonzero-mode one-loop row with ordinary external gauge covariance. Its terms are obtained by Wick expansion of both clovers, the open Wilson line, sea, measure and action as in [the connected graph list][graphs]. The contraction with both Wilson variations attached internally is the ordinary external-clover contribution of the [gluino self-energy][line].

In the quartic jet of $a_2$ first select both constant clovers. They already have total degree four, so every accompanying normal correction is evaluated at $p=0$. The same scalar subtraction removes the disconnected vacuum loop times their tree tensor. A first open-line variation against any translation-invariant scalar correction vanishes: the normal link field has zero spatial-temporal average and its scalar-weighted mean is translation invariant. The remaining connected insertion is exactly the Gaussian open-line correction $-G_0\Sigma_N G_0$ of [equation (2) of the self-energy calculation][line], including its quadratic Wilson vertex. Here $G_0$ denotes the free thermal Wilson inverse in that expression.

For the two constant clovers the degree-four angular average of a fixed plane, color component and its matching component is $16Q/(6\cdot3)$. Other plane/color covariances vanish under reflections and color rotations. The factor $16$ is the square of the leading quaternion clover coefficient. The ordinary quartic residue sends $Q$ to $3$, so the covariance multiplying this open-line correction is
$$
 \frac{16\cdot 3}{6\cdot3\cdot8N^4}=\frac1{3N^4}.
$$
This is the compact ordered tree clover covariance in each plane and color. Equivalently its spatial zero-mode covariance is the one in the [compact tree proof][tree]. The two external placements of the internally contracted gluino self-energy now use exactly the full compact tree covariance. Their quotient derivative at the compact ordered rows is $\alpha_*+O_M((1+\log N)/N)$ by [the gluino-line estimate][line]. The remaining connected graphs of $a_4(0)$ are bounded by $C_M(1+\log N)^2/N$ after projection at these same rows, by the [sea][sea], [gauge][gauge] and [composite-source][graphs] estimates. These use only the bounded ordered rows and their positive denominator margin for projecting the non-self-energy remainder.

For the rest of $a_2$, use the leading relative density $J_0(p)p_m(p,0)/(J_0(0)p_m(0,0))$ and the normalized Gaussian at fixed $p$. After the spin traces the remaining terms are (i) the product of two linear normal clovers with the undisturbed constant-background inverse and (ii) one constant clover paired with a one-ended normal source response. Terms with one linear normal clover times the first scalar density/action correction vanish by the same zero-mean argument, since the open line in these terms is fixed. We bound both types before the determinant. In these bounds $h=1/N$. All momentum lengths are centered distances on the momentum torus.

## Vacuum and harmonic bounds on the physical mass window

The relative vacuum density at the center has degree-two quaternion jet $O_M(N^2)$ and degree-four jet $O_M(N^4(1+\log N))$ throughout $|m|\le M/N$. The fourth log-derivative estimate in [the harmonic calculation][harmonic] uses only the bound $C_M/|q|$ for the thermal Wilson inverse and applies unchanged. For the second log-derivative use the [exact flat determinant formula][density] on each single-axis quaternion line. Global color rotations and independent axis reflections determine the whole Hessian from these restrictions. On the periodic grid the mass-independent estimate is unchanged. On the thermal grid the Hessian of $\log\Delta_m(q)$ and its order-$s$ momentum derivatives are bounded by $C_{M,s}|q|^{-2-s}$ near zero. In fact the denominator has lower bound $c(|q|^2+m^2)$ there because $(m+W)^2\ge m^2/2-W^2$ and the Wilson term $W$ is $O(|q|^2)$. Its first derivative is $O(|q|+|m|)$ and its higher derivatives are bounded. Away from zero the doubler gap persists for all sufficiently large $N$.

The Hessian integral is zero by periodicity, excising the massless origin with boundary error $O(\epsilon^2)$ if necessary. On a shell of radius $r\ge h=1/N$, a smooth cutoff and six integrations by parts in the [grid sampling formula][density] bound the normalized sampling error by $C_M h^6 r^{4-2-6}$. Summing shells and estimating the core integral plus its bounded number of retained samples directly costs $C_M h^2$. The unnormalized quaternion Hessian thus costs $C_M N^4h^2$. The square of this log Hessian in the density's fourth derivative obeys the stated fourth-jet bound.

For either harmonic spin row at $|m|\le Mh$, a degree-$k$ derivative of the constant-link inverse, $k=2,4$, has temporal Fourier amplitude bounded by $C_M N^k$ at zero spatial momentum, also after the scaled centered time difference. This is the absolute inverse-power sum in [the harmonic estimate][harmonic]. For $k=0$, put $a=1+m>0$ for large $N$. At $1\le j<N$ the two $\gamma_0$ eigenspaces of the free inverse have exact antiperiodic Fourier coefficients $a^{N-j-1}/(1+a^N)$ and $-a^{j-1}/(1+a^N)$, by summing the geometric series for $(a-z^{\mp1})^{-1}$ at $z^N=-1$. Both have absolute value at most one, and their dots at $j=N/3$ at most $N|a-a^{-1}|/2\le C_M$. Combining clover derivatives, these three inverse bounds and the density jets, then restoring the factor $1/(4N^4)$ from [the harmonic computation][harmonic], gives $O_M(1+\log N)$ for all canonical harmonic rows and their dots. The full-window ordered determinant margin and the factor $1/N$ in the measured mass give an $O_M((1+\log N)/N)$ projected harmonic contribution.

## Two linear normal clovers

In ordinary link Fourier coordinates the transverse projector at periodic momentum $q\ne0$ is the orthogonal projection off the symbol of the lattice gradient. Its momentum derivatives of order $s$ cost $C_s|q|^{-s}$ near zero, by the explicit gradient symbol $e^{iq_\nu}-1$. In the following bounds all smooth pieces away from zero have bounded derivatives of the stated orders. The gauge pair symbol is the product of the linear clover symbols with the inverse of the Wilson Hessian on this fixed transverse subspace. At $p=0$ each clover symbol vanishes to first order at $q=0$ and the Hessian is a constant multiple of $|\widehat q|^2I$ there on nonzero momenta. Its first constant-field derivative vanishes at zero momentum to first order in $|q|$, since the restriction of the action to constant links starts in degree four. Higher field derivatives of the local unprojected vertices are bounded. These are the same Hessian estimates used in [the vector projection][harmonic].

For the homogeneous degree $i$ field derivative of the gauge pair, a further $s$ momentum derivatives therefore give a bound $C_{i,s}|q|^{-i-s}$. One proof expands the inverse in its finite Neumann coefficients about the free transverse inverse: each order-$k$ differentiated Hessian between successive free inverses costs at most $C_k|q|^{-k}$ relative to the undifferentiated symbol. Differentiating a linear clover with respect to the field can remove at most one of its initial momentum factors. Momentum differentiation of the finite link vertices or the projectors loses at most one power each time. For the degree $l$ field derivative of the thermal inverse the corresponding bound is $C_{M,l,s}|q|^{-1-l-s}$. It follows from its free denominator and the inverse differentiation formula. All statements are needed only at $p=0$, through $i+l\le4$.

After spatial summation the common spatial momentum is summed with $N^{-3}$. Each of the two independent temporal Fourier transforms carries $N^{-1}$. For $r=h+|\mathbf q|$, the gauge transform at separation $j=N/3$ or either adjacent time is bounded by
$$
 C_i r^{1-i}(Nr)^{-6},
$$
and the fermion transform by $C_{M,l}r^{-l}(Nr)^{-6}$. Indeed six cyclic differences in temporal momentum leave the phase divisor $|1-e^{2\pi i j/N}|^6$ bounded below. Each difference supplies $C h$ times one momentum derivative. Summing the resulting bound over time momenta with weight $1/N$ costs $C r^{1-i-6}$ for the gauge symbol and $C_M r^{-l-6}$ for the inverse. When $\mathbf q=0$, define the omitted gauge zero-mode symbol to be zero. On the bounded number of grid sites within six steps of either singular clock use the undifferentiated bound with scale $h$, which gives the same estimate. This also handles the antiperiodic seam and any differentiating path crossing the origin. For a normalized time difference multiplied by $N$, split the product difference by translation of one transform at a time. Its extra multiplier $N(e^{\pm iu}-1)$, with $u$ the corresponding temporal momentum, costs at most $C N r$ in these estimates by the discrete product rule and the same summation.

The product therefore costs $C_M N^{i+l-4}$ after spatial summation, also for the dotted rows: scale spatial momentum by $N$ and sum $(1+|N\mathbf q|)^{1-i-l-12}$ with at most one extra factor $1+|N\mathbf q|$. The finite trigonometric phases for the original leaves obey the same differentiated bounds. The remaining density jets of degrees zero, two and four are bounded by $1,C_M N^2,C_M N^4(1+\log N)$, respectively, by the vacuum estimates above. The total degree is four. The canonical row multiplier $N^4$ cancels the volume in $1/(8N^4)$. Each canonical two-linear-clover contribution to the quartic term, including the scaled time differences, is consequently $O_M(1+\log N)$.

## One constant clover

In the mixed term spatial summation fixes the external gluino's spatial momentum to zero. Its temporal momentum $u$ is antiperiodic. At the other end the amputated response is the Gaussian expectation of
$$
 Q_p(v,v)\,\xi-L_p(v)G_pD_{1,p}(v)\,\xi ,
 \tag{2}
$$
with the appropriate full or electric clover spin matrix and an external color spinor $\xi$ of momentum $(u,0)$. Here $G_p$ is the constant-background thermal inverse and $D_{1,p}$ its Wilson matrix's first normal variation. The opposite endpoint has the charge-conjugate transpose and the reversed line momenta. Denote the order-$k$ quaternion jet of (2) by $K^{[k]}(u,m)$. At $p=0$ the amputated response has one free adjoint slot and is invariant under simultaneous color rotation, so $K^{[0]}(u,m)=0$ for every $u,m$. The constant clover begins in degree two and is even in $p$. The vacuum density has no linear term. Consequently only $G_0 K^{[2]}$ and the first field variation of $G_p$ times $K^{[1]}$ are needed, together with their reversed placements. These are multiplied by the leading constant clover tensor. No derivative of the density survives in these mixed terms.

There is a second cancellation. At zero external momentum and zero mass in infinite volume the **entire first derivative** of (2) vanishes by [the endpoint identity, equation (3) and its proof][graphs]. Indeed at first order the two external adjoint colors form the unique invariant bilinear, so it suffices to test a single constant Cartan angle and a Cartan spinor. The source proof changes the Gaussian complement at a commuting field, carries the quadratic clover through the coordinate change and shifts the charged loop momentum. The boundary flux at an omitted ball of radius $\epsilon$ is $O(\epsilon)$. The opposite source follows by the Wilson transpose identity with its order preserved. This cancellation uses the sum in (2).

For completeness the following finite-grid estimates quantify its use. Write $\Delta$ for one forward temporal momentum step of length $2\pi h$. Matrix norms below can be taken entrywise up to a fixed constant:
$$
\begin{aligned}
 |K^{[1]}(u,m)|&\le C_M(|u|+h)(1+\log N),&
 |\Delta K^{[1]}(u,m)|&\le C_M h(1+\log N),\\
 |K^{[2]}(u,m)|&\le C_M(1+\log N),&
 N^{-1}\sum_{u\;\mathrm{thermal\ frequencies}}|\Delta K^{[2]}(u,m)|
    &\le C_M h(1+\log N)^2.
\tag{3}
\end{aligned}
$$
To prove these bounds, the second term in (2) is one $1/N^4$ loop sum over periodic $q\ne0$ with one gauge covariance, one linear clover, one internal thermal inverse at $q+(u,0)$ and one bounded Wilson link vertex. Momentum signs and finite source offsets only replace frequencies by their negatives or add smooth phases. The clover-covariance product starts at order $|q|^{-1}$. With $k$ field derivatives the summand is bounded by a finite sum of products $C|q|^{-a}|q+(u,0)|^{-b}$, with worst powers $a,b\ge1$, $a+b\le2+k$, each at most $1+k$. Smooth factors may always be bounded using the same majorants on the compact zone. The quadratic clover term has one local gauge covariance, with loop cost at most $C|q|^{-2-k}$ and no external frequency dependence. An external momentum difference in the fermionic term introduces $Ch$ and at most one extra power on the internal gluino. This follows from the exact resolvent identity at the two adjacent antiperiodic frequencies. Their distances, truncated below by $h$, are comparable with a numerical constant even across the seam. Differences of smooth vertices obey the same bound with fewer singular factors.

At fixed $u$, normalized sums with $a+b\le4$ are bounded by $C(1+\log N)$ by Hölder and the individual fourth inverse-momentum sums on the two grids. This proves the bounds on $K^{[2]}$ and $\Delta K^{[1]}$. To bound $K^{[1]}$ itself, compare its summand with the periodic zero-external-momentum, zero-mass summand on the same retained $q\ne0$. Apply the resolvent identity between the two endpoint frequencies directly; the Wilson symbol difference costs $C(|u|+|m|)$ and the two inverses are at the two retained momenta. Differencing the other smooth vertices costs at most the same. At most four singular powers occur in that comparison, giving $C_M(|u|+|m|)(1+\log N)$. The reference summand is bounded by $C|q|^{-3}$ with momentum gradient bounded by $C|q|^{-4}$. Its Riemann-sum error from the corresponding integral is $C h(1+\log N)$: use the gradient on cells away from zero and integrate $|q|^{-3}$ over the omitted core. The integral vanishes by the endpoint identity above. This proves the first bound of (3), since $|m|\le Mh$.

For $\Delta K^{[2]}$ the worst sum has $a+b\le5$, with $1\le a,b\le4$. Average over $u$ as well. At fixed spatial loop momentum, summing the two time coordinates $q_0,u$ is equivalent to summing the periodic and thermal coordinates $q_0,q_0+u$ independently. For $r=h+|\mathbf q|$ and $r\le1$, the temporal sum of a power $d>1$ is bounded by $C r^{1-d}$, and for $d=1$ by $C(1+|\log r|)$, omitting the periodic origin when needed. The remaining three-dimensional normalized sum is controlled by dyadic shells down to $r=h$. At $a+b=5$, the pairs $(2,3),(3,2)$ give $r^{-3}$; the pairs $(1,4),(4,1)$ give $r^{-3}(1+|\log r|)$. Their shell sums cost at most $C(1+\log N)^2$. At lower total degree the spatial shell sum is bounded, including for two logarithms at $a=b=1$. The region $r>1$ has bounded cost. This proves the last bound of (3).

The external free line and its first field derivative obey bounds $C_M/(h+|u|)$ and $C_M/(h+|u|)^2$; one grid difference costs a further $C h/(h+|u|)$. Absolute time summation of the two mixed terms now costs $C_M(1+\log N)^2$. For their scaled time difference multiply by $N\sin u$ and sum by parts once against the physical-separation phase. The external factors $\sin u\,G_0$ and $\sin u\,G_p^{[1]}|_{p=0}$ are bounded by $C_M$ and $C_M/(h+|u|)$, respectively. Their grid differences are bounded by $C_M h/(h+|u|)$ and $C_M h/(h+|u|)^2$. Applying the discrete product rule and (3), the averaged differences of the two products with $K^{[2]}$ and $K^{[1]}$ are bounded by $C_M h(1+\log N)^2$. The external $N$ cancels $h$. Each mixed contribution to the canonical quartic row and its dot is thus $O_M((1+\log N)^2)$, again using $N^4/(8N^4)=1/8$.

All quartic derivatives above act on a fixed twelve-dimensional polynomial space, so applying the exact quartic differential functional preserves these bounds up to a constant. The ordered scaled rows are bounded and their determinant stays away from zero on the stated mass window. The derivative of the scaled ratio costs a bounded constant. Passing to the measured mass supplies $1/N$. Together with the connected mass insertion, the non-self-energy graphs and the harmonic estimate this proves (1). In particular the complete quadratic coefficient of the original compact mass is positive for every sufficiently large admitted period, uniformly on this ordered mass window. At $g_N^2=K/\log N$ the post-extraction remainder still depends on the cutoff. The physical lower-side sign required by B08.3.3 remains open.

## The shift of the actual ordered Ward root

For sufficiently large compatible $N$ the [ordered physical mass calculation][ordered] gives a simple zero $m_N^{(0)}$ with $N^4m_N^{(0)}\to-\beta_\chi$ and slope $\partial_m\mathfrak m_N^{(0)}(m_N^{(0)})=1+O(N^{-1})$. Here $\beta_\chi$ is the ordered critical shift of that calculation. Fix such an $N$. For small positive $g$ let $m_{\rm low}(g)$ be the nearby zero of the complete two lower terms on the left of (1), that is, of $N^{-1}\mathscr R(c^0+B/L)+g(NL)^{-1}D\mathscr R_{c^0+B/L}[D]$ as a function of $m$. Let $m_N(g)$ be the nearby zero of the actual measured Ward mass. Both roots exist uniquely in a fixed neighborhood of $m_N^{(0)}$ for all sufficiently small $g$ at this period. Indeed both functions and their mass derivatives converge there to the ordered function and its derivative. For the exact function apply the fixed-period normal integral and radial estimates in [the central residue][residue] after one mass derivative: on the central chart the thermal inverse and coefficients are smooth on a compact mass neighborhood, the clovers retain their normal vanishing, and on the exterior the marks and their mass derivatives are the original finite Berezin polynomials. The same time-independent saddle estimates give the power remainder uniformly there. Continuity, the opposite endpoint values in this neighborhood and the positive local slope give existence and uniqueness.

The exact mass evaluated at $m_{\rm low}(g)$ is $g^2$ times the fixed-period coefficient at $m_N^{(0)}$, plus $o_N(g^2)$, by uniformity in that fixed neighborhood and continuity of the coefficient. The mean-value theorem on the segment between the two roots therefore gives
$$
 \lim_{g\downarrow0}\frac{m_N(g)-m_{\rm low}(g)}{g^2}
 =-\frac{\text{coefficient in (1) at }m_N^{(0)}}
          {\partial_m\mathfrak m_N^{(0)}(m_N^{(0)})}
 =-\alpha_*+O\!\left(\frac{(1+\log N)^2}{N}\right).
 \tag{4}
$$
Subtracting the root of the entire lower expression here also retains the induced inverse-logarithmic and fractional shifts of the root. The weak-coupling neighborhood has been chosen at fixed period.

## Mass calibration for each of the original normalized rows

The bounds above also determine the leading additive mass shift that cancels the linear growth in $N$ in each of these normalized Ward rows. For each canonical reading divide the marked integral by its original vacuum. Extract its $g^2$ coefficient by subtracting the full rational zeroth term in $L$ and its full linear-$g$ variation in this **normalized** reading, just as in the mass quotient. Equivalently apply the ratio derivative to the raw marked and vacuum coefficients of [the central calculation][residue]. Uniformly for $|m|\le M/N$, its difference from $\alpha_*\partial_m c^0$ is $O_M((1+\log N)^2)$ in each component, including the scaled time differences.

Indeed the error bound for each connected graph after removing the constant part of the gluino self-energy is already a row bound. For that constant part the inserted line is exactly $-\alpha_* G_0^2=\alpha_*\partial_m G_0$. The compact ordered tree clover covariance is mass-independent, and the tree vacuum cancels. This gives the indicated derivative for the entire ordered row. After the common vacuum subtraction used above, the vacuum's own remaining raw coefficient is the quartic differential of its leading relative density divided by $8N^4$, hence $O_M(1+\log N)$ by the vacuum estimates. Subtracting it times the bounded ordered marked row preserves the bound. These statements use the same normalization in all rows.

For a bounded real constant $a$, take the bare mass $z/N-ag^2$ at fixed period, with $|z|\le M$. Subtract the two full lower terms of the *unshifted* normalized row at $m=z/N$ before taking its $g^2$ coefficient. The shift subtracts exactly $a\partial_m c^0$ from the preceding coefficient: at fixed period the mass derivative of the complete lower row tends to $\partial_m c^0$, and the finite-period expansion is uniform with one mass derivative. Thus the choice $a=\alpha_*$ leaves all these coefficients $O_M((1+\log N)^2)$. Dividing by $N$, each tends to zero.

Conversely, already the full scalar row forces this choice in the cutoff limit. For the full canonical scalar $C_1$, the [ordered physical formula][window] has continuum value $-12z F_{|z|}(s)$ at physical time $s=j/N$, with $F_0(s)=(1-2s)/4$. The same source proves convergence of one $z$ derivative. At $s=1/3$ its slope at $z=0$ is $-1$. Hence
$$
 \lim_{N\to\infty,\,3\mid N}\frac1N
 \big[\text{normalized full scalar }g^2\text{ coefficient on }m=-ag^2\big]
 =a-\alpha_* .
 \tag{5}
$$
For its canonical scaled centered difference the limit is $6(\alpha_*-a)$, since $\partial_s[-12zF_0(s)]=6z$ to first order. In particular the untuned normalized scalar coefficient grows linearly in $N$. The cancellation at $a=\alpha_*$ concerns the extracted quadratic coefficient on that bare-mass curve.

[window]: ../../stage45_ordered_physical_ward_20261128/ordered_ward_physical_window.md

[ordered]: ../../stage45_ordered_physical_ward_20261128/ordered_ward_next_coefficient.md

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2540f4154aa9c74b52ac14f57cdb65ec0757d397
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[residue]: compact_ward_quadratic_residues.md
[harmonic]: harmonic_scalar_octic.md
[graphs]: ../../stage45_ordered_physical_ward_20261128/ward_source_connection_diagrams.md
[line]: ../../stage45_ordered_physical_ward_20261128/ward_self_energy_projection.md
[sea]: ../../stage45_ordered_physical_ward_20261128/ward_fermion_sea_polarization.md
[density]: compact_ward_fractional_bound.md
[gauge]: ../../stage45_ordered_physical_ward_20261128/ward_pure_gauge_polarization.md
[schur]: ../../stage45_20261128/thermal_schur_mass.md
[tree]: ../../stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md

Distinct internal OpenAI Codex reviewers `scope_review` and `transfer_review` checked the Gaussian placements, the vacuum subtraction, the endpoint cancellation and both types of Fourier sums. The latter reviewer also checked the componentwise retuning and its two slope signs. The matching plane/color operator was checked in all 324 entries using the exact quartic differential. The existing `verify_ward_source_graph_degrees.py`, `verify_ward_self_energy_projection.py` and `verify_ward_gauge_polarization.py` replays passed. The rational routine `exact_integral_brackets()` in `verify_thermal_schur_mass.py` separately reproduced the enclosure in (1). These finite checks supplement the analytic estimates.
