# A finite-time test of a global SUSY variation in the compact measure

Use the Wilson–Majorana action at zero bare mass on the spatial torus of side $N$ and time period $M$. Keep periodic gauge links, periodic spatial spin, antiperiodic temporal spin and the ordinary physical thermal trace. Take an allowed axial momentum $k=(k_1,0,0)$ with $0<k_1<\pi$. On each spatial slice choose a path from each site $x$ to $y$ with fundamental transporter $U_{xy}$, using the reverse path for the reversed pair and the same paths on each slice. Use the [original spatial clover and link variation (4), (15)](../stage30_20261124/wilson/ward/current_and_ward.md). The even source before subtracting its thermal mean is
$$
 -\frac{2}{g^2N^3}
 \sum_{\substack{x,y\\\mathrm{spatial\ sites}}}e^{-ik\cdot(x-y)}
 \operatorname{tr}_{\mathbf2}
 [F_{12}(x)U_{xy}F_{12}(y)U_{xy}^{-1}].
$$
Denote the centered source by $O_k$. Take its odd variation $Q_\xi O_k$ with the same nonzero commuting spinor polarization $\xi$ at each tested slice. Its row at the second insertion is the physical adjoint, with the spin reflection of the [one-row map (2)](../stage35_20261124/sources/physical_resolution_transfer_bound.md). For either source let $C_{\rm even}(t;g)$ or $C_{\rm odd}(t;g)$ denote its normalized thermal pairing with that adjoint at separation $0<t<M$. All insertions are time-zero operators translated to their respective slices. The thermal mean is a scalar under the field variation. Changing only the gluino variation in [Eq. (54)](walk_ghost.md) gives the identical odd row on this gauge source.

For the background-dependent fermion measure see [Craig](https://arxiv.org/abs/2610.09093) and [Witten, §2.3](https://arxiv.org/html/2611.05051v1#S2.SS3). At a background with a kernel the Grassmann integral with insertions remains defined. In this Wilson calculation its two-row coefficient is a complementary Pfaffian minor, which is essential for the compact estimate below.

**Fixed-period compact limit.** Write $c_{\rm even}(t)$ and $c_{\rm odd}(t)$ for the limits as $g\downarrow0$ at fixed $N,M$. Both exist and are strictly positive at every separated time. They obey different scalar recurrences. For the time difference $D f(t)=f(t+1)+f(t-1)-2f(t)$ and $q=4\sin^2(k_1/2)$,
$$
 \begin{aligned}
 D(D-4q-q^2)c_{\rm even}&=0,\\
 \left(D^2-4qD+\frac{q^4}{(2+q)^2}\right)c_{\rm odd}&=0 .
 \end{aligned} \tag{59}
$$
Use these recurrences where all their time arguments are strictly between zero and $M$.

To pass to the normalized integral use the [rectangular central flat residue (11)](thermal_purity.md) and its [scaled curvature calculation](../wilson_thermal_mass_root/local_review.md). For a product of $j$ clovers divided by $g^j$, its norm is bounded by $C_{N,M}(S_W/g^2)^{j/2}$ since every squared clover is bounded by a constant times the Wilson action $S_W$. Every path is unitary. A single variation of a clover or a path supplies $g$ times a uniformly bounded one-gluino coefficient at fixed periods. All Grassmann integrations here give a Pfaffian or a complementary two-row minor, smooth and bounded on the compact link domain. The same applies to the reflected one-row source, which interchanges the two coherent components and conjugates the coefficients. Absorbing each fixed polynomial in $S_W/g^2$ into $\exp[-S_W/(2g^2)]$ controls the regular charts, the core and the endpoints of the logarithmic annulus just as in (11). In particular shrinking the logarithmic interval of rescaled radial exponents costs its fractional width, also for the weakened action. The central thermal Pfaffian is nonzero by the antiperiodic temporal grid.

In the central annulus, fix the rooted frame and divide the clovers by $g$. Their limits are the sum of the spatially constant commutator field and the linearized Gaussian curl. Every fixed spatial path has identity adjoint transport in this frame at the central orbit. Each spatial Fourier sum kills the constant field separately. For the product of two sources this holds before the conditional Gaussian integration. Terms from varying a path retain one explicit $g$ multiplying two scaled clovers. In the remaining terms $Q_\xi F_{12}/g$ tends to its linearized curl of the endpoint gluino variation. The moment bounds above justify these limits and the mean subtraction. The open-index minor tends to its free thermal value, independent of the rescaled gauge variables. Thus the angular residue and its normalization cancel. This derives the two separated Wick pairings from the full compact quotient.

**Remainder at fixed periods.** In fact the errors in each fixed-time correlation and in both ratios (60) are bounded by $C_{N,M}/\log(1/g)$ at sufficiently small $g$. Paths are fixed here. For the odd ratio the bound can be taken uniform over unit polarizations. To see the rate, use the longest constant row of length $r$ and common unit color axis $n$ from [the rooted chart](../wilson_thermal_mass_root/README.md#2-pure-wilson-normalization-and-the-regular-flat-integral). On $\sqrt g\le r\le\delta$ write the four rows as $r\alpha_\mu n+(g/r)v_\mu$, with $\alpha_\mu=1$, $v_\mu=0$ for the longest row and $v_\mu$ perpendicular to $n$ on the others. Write the mean-zero fluctuation as $g y$. The dimension of that fluctuation is $d=9(MN^3-1)$ and the rescaled volume element, apart from the smooth rooted Jacobian and the angular and Gaussian-coordinate measures, is exactly $g^{d+6}dr/r$.

The Wilson normalization gives $S_W=\sum_{p\,\mathrm{plaquettes}}\|I-U_p\|_{\rm HS}^2$, using the fundamental matrix Hilbert–Schmidt norm. On the true chart each scaled plaquette $(U_p-I)/g$ differs from the leading constant commutator linear in $v$ plus the linearized curl of $y$ by at most
$$
 C_{N,M}(r+g/r^2+g)(1+|v|+\|y\|)^2 .
$$
Indeed for constant rows $A,B$ the commutator of their exponentials minus $I$ differs from $[A,B]$ by at most $C r\|[A,B]\|$. Integrating the conjugations in $[e^A,e^B]$ twice gives this estimate since both row lengths are at most $r$. The perpendicular–perpendicular term in $[A,B]/g$ is $(g/r^2)[v_\mu,v_\nu]$. The linear Taylor term in $g y$ at those constant links differs from its zero-row value after scaling by at most $C r\|y\|$; the quadratic remainder is bounded by $C g\|y\|^2$. Translated and inverse leaves obey the same estimate in their respective frames. The smooth rooted Jacobian, both compact minors and any fixed path or differentiated link coefficient differ from their central values by at most $C_{N,M}(r+g\|y\|)$. These inequalities control the finite products of marked rows by the displayed error times a fixed polynomial in $|v|+\|y\|$. The explicitly differentiated transport also carries its factor $g$.

The exact scaled action is bounded below by $c_{N,M}(|v|^2+\|y\|^2)$ on the chart. Its leading quadratic form obeys the same bound because the longest row has unit rescaled longitudinal coefficient and the nonconstant transverse Laplacian is positive. For the two actions $s,s'$, use $|e^{-s}-e^{-s'}|\le |s-s'|e^{-\min(s,s')}$. The squared-norm formula bounds $|s-s'|$ by $C_{N,M}(r+g/r^2+g)$ times a fixed polynomial. Thus the Gaussian-integrated error on the true angular domain obeys the same bound without the polynomial. Extending the leading Gaussian to the full three longitudinal intervals $[-1,1]$ costs at most $C_{N,M}(g/r^2)^2$: for fixed $v_\mu$ the missing fraction of each interval is $1-\sqrt{\max(0,1-(g/r^2)^2|v_\mu|^2)}\le (g/r^2)^2|v_\mu|^2$. Extending the chart in $y$ beyond a fixed physical coordinate neighborhood costs an exponentially small Gaussian tail in $1/g^2$. One can use a product neighborhood in the constant and mean-zero coordinates at each center. Its exterior away from all centers is covered by the regular flat estimate and a compact set of strictly positive action.

Integrating the error in $dr/r$ costs a bounded amount: $\int_{\sqrt g}^{\delta}dr\le\delta$, $\int_{\sqrt g}^{\delta}g\,dr/r^3\le1/2$ and $g\log(\delta/\sqrt g)$ is bounded. The squared domain-error factor is smaller than $g/r^2$ there. The core and the regular charts with the scaled insertions cost at most $C_{N,M}g^{d+6}$ by the weakened-action bound. Each raw integral therefore differs from its leading $g^{d+6}\log(1/g)$ coefficient times that factor by at most $C_{N,M}g^{d+6}$. Apply this also to the denominator and the one-point function before centering. For the odd source each entry of the finite spin matrix has this bound; strict positivity of the limiting matrix gives uniform division on the unit spin sphere.

In midpoint Fourier coordinates the magnetic row is $i\sin k_1$ on the transverse component $A_2(k)$ of the canonically scaled gauge link. Its SUSY variation replaces $A_2(k)$ by the corresponding $\lambda(k)^T C\gamma_2\xi$, since the endpoint factor in direction two is one. Here $\lambda$ is the canonical gluino, $C$ the charge matrix and $\gamma_2$ the spatial Clifford matrix of (15). The centered even pairing is a strictly positive constant times the square of
$$
 \frac{e^{-tE_b}+e^{-(M-t)E_b}}{2\sinh E_b(1-e^{-ME_b})},
 \qquad \cosh E_b=1+q/2.
$$
This follows by contracting the two axial rows across the time slices. The time-independent self-contraction cancels on centering. For the odd source there is one such gauge propagator and one thermal Wilson spin row. The gluon momentum distinguishes the two assignments of $k,-k$ in the odd row. In the forward row the two reflected gluino residues summed over these assignments have strictly positive least eigenvalue, by the [pole equation and spin reflection](ghost_poles_review.md). Antiperiodic images give the fermionic denominator $1+e^{-ME_f}$, with forward and backward canonical thermal weights nonnegative. Equivalently the positive trace pairing in the finite nonzero-momentum Gaussian modes gives strictly positive weight for the creation transition from the vacuum. The backward spin reflection follows by the ordinary thermal trace or by the negative-time inverse with its antiperiodic image sign. The odd pairing contains only exponentials with rates $\pm E_b\pm E_f$. The momentum sum removes the constant gauge modes throughout this argument.

On an exponential of rate $s$ the time difference has eigenvalue $2(\cosh s-1)$. For this axial massless Wilson mode the [two poles (57)](ghost_poles.md) satisfy
$$
 \cosh E_b=1+q/2,\qquad
 \cosh E_b-\cosh E_f=\frac{q^2}{4(1+q/2)} .
$$
The even rates give eigenvalues $0,4q+q^2$. Define $y_\pm=2[\cosh(E_b\pm E_f)-1]$. Hyperbolic addition and the identity $\cosh^2 s-\sinh^2 s=1$ give
$$
 y_++y_-=4(\cosh E_b\cosh E_f-1)=4q,\qquad
 y_+y_-=4(\cosh E_b-\cosh E_f)^2=\frac{q^4}{(2+q)^2}.
$$
These are (59), including the thermal wrap contributions.

**Seven original time separations.** Take $4\mid N$, $k_1=\pi/2$, $M\ge8$ and $4\le t\le M-4$. Here the even eigenvalues are $0,12$ and the odd eigenvalues are $4\pm\sqrt{15}$. The polynomial
$$
 h(y)=\frac{y(12-y)(33-4y)}{49}
$$
vanishes at both even eigenvalues. At an odd eigenvalue $y^2=8y-1$, giving $y(12-y)=4y+1$ and $(4y+1)(33-4y)=49$. Consequently the following are limits of normalized compact gauge-invariant correlations at exactly the same mass, coupling, and periods in both channels:
$$
 \lim_{g\downarrow0}\frac{h(D)C_{\rm even}(t;g)}{C_{\rm even}(t;g)}=0,
 \qquad
 \lim_{g\downarrow0}\frac{h(D)C_{\rm odd}(t;g)}{C_{\rm odd}(t;g)}=1 .
 \tag{60}
$$
The seven arguments $t-3,\ldots,t+3$ avoid all coincident contacts. At each such fixed box and polarization the two ratios differ by more than $1/2$ at all sufficiently small positive couplings. Their finite-coupling values need not equal their limits. This measures the lattice dispersion splitting in thermal source correlations. The unbroken vacuum supercharge test of [Eq. (57)](ghost_poles.md) uses infinite time.

**Cost of resolving soft modes.** Any linear filter with coefficients $c_s$ supported at integer time shifts $|s|\le R$ which kills the constant and equals one on *both* odd exponentials of rates $\pm(E_b-E_f)$ satisfies
$$
 1=\sum_{\substack{|s|\le R\\\mathrm{time\ shifts}}}
       c_s[\cosh(s(E_b-E_f))-1]
 \le [\cosh(R(E_b-E_f))-1]
       \sum_{\substack{|s|\le R\\\mathrm{time\ shifts}}}|c_s|,
 \tag{61}
$$
where the inequality uses the absolute value of the sum also for complex coefficients. For fixed $R\ge1$, $\lim_{k_1\downarrow0}(E_b-E_f)/k_1^3=1/4$ by (57). Hence the lower limit of $k_1^6\sum_s|c_s|$ is at least $32/R^2$. Even when the radius grows at fixed positive $R k_1\to L$, the lower limit of $k_1^4\sum_s|c_s|$ is at least $32/L^2$. This cost concerns exact separation of the indicated thermal rates. Both the residue constants and the coupling threshold in (60) depend on the box. A bound on the renormalized Ward defect on $g^2=K_0/\log N$ for fixed physical sources remains open.

**Spectral consequence for the interacting transfer.** Fix $M\ge10$ and $5\le t\le M-5$. For either of the two sources take the positive probability on physical transfer energy differences with weights
$$
 \frac{e^{-(M-t)E_i-tE_j}|A_{ij}|^2}
 {\sum_{\substack{l,h\\\mathrm{physical\ states}}}
             e^{-(M-t)E_l-tE_h}|A_{lh}|^2}.
$$
Here $E_i$ are the dimensionless eigenvalues of the negative logarithm of the vacuum-normalized finite-box transfer, and $A_{ij}$ are matrix entries of the actual source between its eigenvectors. The compact positive transfer is trace class; its spectral sums with bounded fixed-$g$ one-slice sources converge at the nine interior times used below. The physical one-row adjoint enters the absolute square. With $y=2[\cosh(E_i-E_j)-1]$, the expectation of a polynomial of degree at most four equals its time-difference operator applied to the relevant correlation divided by that correlation at $t$. This identity follows termwise from the positive spectral sum at each shifted time.

Let $a<b$ be the two roots in (59) for the chosen source. Applying this identity to $(y-a)^2(y-b)^2$, the fixed-period remainder estimate gives
$$
 0\le\mathbb E_g[(y-a)^2(y-b)^2]\le\frac{C_{N,M}}{\log(1/g)},\qquad
 \Pr_g\!\left(\operatorname{dist}(y,\{a,b\})\ge\delta\right)
 \le\frac{4C_{N,M}}{(b-a)^2\delta^2\log(1/g)} . \tag{62}
$$
The farther root is at distance at least $(b-a)/2$. To determine the two separate weights, put $z=(y-a)/(b-a)$. The cubic $1-3z^2+2z^3$ has values one and zero at the respective roots and vanishing derivative at both. Its difference from the indicator of $y\le(a+b)/2$, divided in absolute value by $(y-a)^2(y-b)^2$, is bounded on the nonnegative axis: both double zeros are removable, the midpoint jump has nonzero denominator, and the quotient tends to zero at infinity. Hence the probability below that midpoint differs from the limiting Wick weight by at most $C_{N,M}/\log(1/g)$, by (62) and the cubic time identity.

For even $M$ and $t=M/2$, both limiting source laws put exactly one half of their mass at each of their two roots. The two terms of the single periodic gauge propagator have equal weight at this time. For the even square their product gives weight $1/2$ on equal signs and $1/2$ on opposite signs. For the odd product, conditioning on either sign of the gluino rate leaves the two signs of the gauge rate equally weighted, independently of the polarization. In particular at $k_1=\pi/2$ the two root sets $\{0,12\}$ and $\{4-\sqrt{15},4+\sqrt{15}\}$ are disjoint. Choosing the union of small fixed neighborhoods of the two even roots in (62) proves that the total variation distance (the supremum of event-probability differences) of the two *interacting* source-weighted laws is at least $1-C_{N,M}/\log(1/g)$ for sufficiently small positive $g$. These laws describe transitions in a thermal trace at this regulator.

**Physical energy at fixed spatial momentum.** Give the torus side length one, so its lattice spacing is $1/N$. For even $M=N\ge10$, use the midpoint and fix a positive integer spatial Fourier label $j<N/2$ with $k_1=2\pi j/N$. Express each law in the absolute physical transition frequency $N\operatorname{arcosh}(1+y/2)$. At each fixed $N$ the two limiting probability laws as $g\downarrow0$ are
$$
 \frac{\delta_0+\delta_{2NE_b}}{2},
 \qquad
 \frac{\delta_{N(E_b-E_f)}+\delta_{N(E_b+E_f)}}{2}.
 \tag{63}
$$
Here $\delta_s$ is a unit point mass at frequency $s$. Equation (62) and the midpoint weights give weak convergence. The bounded fourth moment of $y$ at fixed $N$ gives uniform integrability of the physical frequency, so the convergence also holds in the distance $W_1$, the infimum of the mean absolute frequency difference over couplings of the two probability laws. Indeed truncate at a fixed upper frequency, use weak convergence on that compact interval and then bound the tails by the moment estimate.

On the real line the coupling pairing lower atoms together and upper atoms together minimizes that distance: uncrossing two pairs only decreases the sum of absolute differences. In (63) each of those differences is $N(E_b-E_f)$. Thus for the two actual thermal laws at coupling $g$, denoted in this display by their sources,
$$
 \lim_{g\downarrow0}W_1(O_k,Q_\xi O_k)=N(E_b-E_f),\qquad
 \lim_{\substack{N\to\infty\\ N\ \mathrm{even}}}
 N^2\lim_{g\downarrow0}W_1(O_k,Q_\xi O_k)
 =\frac{(2\pi j)^3}{4}. \tag{64}
$$
The last equality uses the axial coefficient in (57). Both ordered physical laws converge to $(\delta_0+\delta_{4\pi j})/2$. This recovers a common continuum transition law for the two probes in the weak-coupling-first limit and gives the coefficient of their finite-spacing difference. Equations (62)–(64) do not interchange the coupling and period limits.

**A conserved implementation on the compact Hilbert space.** Fix $4\mid N$, $k_1=\pi/2$, $M\ge10$, $5\le t\le M-5$ and a unit spinor polarization. Write $T$ for the original finite-box physical transfer and $H=-\log(T/\|T\|)$ for its vacuum-subtracted dimensionless Hamiltonian. Suppose an odd operator $Q$ preserves its energy eigenspaces and generates the prescribed odd row on the even source $O_k$. The required commutator equality can be imposed just on pairs of energy eigenspaces. On the eigenspace of energy $E$ assume its squared operator norm is at most $K_g(1+E)$. Then for sufficiently small $g$,
$$
 K_g\ge c_{N,M}\log(1/g),\qquad c_{N,M}>0. \tag{65}
$$
This applies also when $Q$ depends on $g$. In particular the usual fixed-coefficient supersymmetry energy bound cannot implement this particular link variation at all sufficiently small positive couplings on the fixed regulator.

For the proof, set $p(y)=y(y-12)^2$ on $y\ge0$. Write $A_{ij}$ for the entire block of the scalar source between physical energy eigenspaces of energies $E_j,E_i$. Then the block of its putative odd variation is $Q_i A_{ij}-A_{ij}Q_j$. Its squared Hilbert–Schmidt norm is bounded by $2K_g(2+E_i+E_j)\|A_{ij}\|_{\rm HS}^2$. Multiply by $p(y)\ge0$ with $y=2[\cosh(E_i-E_j)-1]$ and by the two thermal weights at separation $t$. Since $2+E_i+E_j\le2e^{E_i+E_j}$, shortening the two thermal arcs by one step gives the exact inequality
$$
 [p(D)C_{\rm odd}^{M}](t)
 \le 4 K_g\,\|T\|^2\frac{Z(M-2)}{Z(M)}
        [p(D)C_{\rm even}^{M-2}](t-1). \tag{66}
$$
The superscript denotes the thermal period, and $Z(M)=\operatorname{Tr}_{\rm phys}T^M$. The shortened trace has the same spatial transfer and physical operator. Centering the even source at the shorter period changes only diagonal zero-frequency terms, which $p(0)=0$ removes. The source commutator on the left is assumed only for the original operator. Each time separation used in (66) is interior, including at $M=10$.

The temporal kinetic kernel on one bond has norm its Haar integral $\lambda_0$. By the $SU(2)$ class measure,
$$
 \lambda_0=\frac2\pi\int_0^\pi\sin^2\theta\,
 e^{-\beta(1-\cos\theta)}d\theta\le C\beta^{-3/2},\qquad \beta=4/g^2.
$$
Use $\sin^2\theta\le\theta^2$ and $1-\cos\theta\ge 2\theta^2/\pi^2$. The spatial plaquette factor is at most one and the finite spatial Fock density is bounded independently of $g$ at zero mass. There are $3N^3$ spatial bonds, whence $\|T\|\le C_Ng^{9N^3}$. Equation (11) at periods $M-2$ and $M$ gives $Z(M-2)/Z(M)\le C_{N,M}g^{-18N^3}$. The prefactor multiplying $4K_g$ in (66) is consequently bounded. At the shorter period, $p$ vanishes at both roots of the even recurrence; the compact remainder bounds this positive moment by $C_{N,M}/\log(1/g)$. At the original period $p$ is strictly positive at both odd roots and the odd Wick pairing has positive norm. This proves (65) by division. The constants can be uniform on unit spinor polarizations. The bound refers to implementation of the specific finite-spacing Wilson row and the original Hamiltonian. The proof does not give a lower bound uniform in the lattice period.


The same calculation gives an error bound without assuming a commutator representation. For a source $B$, use its positive thermal norm at separation $t$, whose square is its physical pairing with $B^\dagger$; restricting the matrix-block sum to an event in $y$ gives the corresponding seminorm. Take the event $1/16\le y\le8$. Both odd roots lie in its interior, and (62) bounds the odd squared norm outside it by $C_{N,M}/\log(1/g)$. On the event $p(y)\ge1$. For every energy-preserving $Q$ with the fixed bound $K(1+E)$ on its squared block norm, (66) applied to the blocks of $[Q,O_k]$ bounds their squared seminorm on the event by $C_{N,M}K/\log(1/g)$. These block sums are finite by the shorter interior-time estimate even if the operator commutator is only defined as a form. The triangle inequality there, and the positive lower bound on the original odd norm, give
$$
 \frac{\|Q_\xi O_k-[Q,O_k]\|_{M,t}}{\|Q_\xi O_k\|_{M,t}}
 \ge 1-\frac{C_{N,M}(1+\sqrt K)}{\sqrt{\log(1/g)}}. \tag{67}
$$
For each fixed $K\ge0$ the infimum of the left side over these conserved odd operators tends to one: $Q=0$ attains a ratio of one at every coupling. No conservation of the Gibbs state under an odd symmetry has been assumed. The high lattice momentum in (67) and the physical low-momentum limit (64) probe different sectors of the same cutoff theory.

**Finite calculation on logarithmic running.** For $M=N$, take the spatial paths above of length at most $3N$, and fix $g^2=K_0/\log N$. The full normalized two-point functions appearing at the interior times in (59)–(64), before division by a source two-point function, admit absolute angular compression error at most $C_DN^{-D}$ for any fixed $D>0$ at doubled bond spin cutoff $\lceil A_D\beta\rceil$. In fact the uncentered scalar slice multiplier has norm at most $C N^3/g^2$ by the clover bound, unitarity of each path, and the $N^{-3}$ normalization of the $N^6$ terms. Varying each such word gives at most $C(1+N)$ one-row insertions with coefficient at most $C/g$ before the normalized site sum. Each spatial path split at a variation is a product of two bounded matrices, with a fixed number of color indices meeting the gluino. The physical [one-row map](../stage35_20261124/sources/physical_resolution_transfer_bound.md) bounds the relative slice operator norm of the total odd source by $C N^4\|\xi\|/g$. These are neutral one-time sources with no temporal legs.

In the kinetic-centered transfer each marked step is $G^\dagger A G$, where $G^\dagger G=T$ and $A$ is this bounded relative slice operator. Placing the projection onto the angular cutoff on the two outside legs, the [repeated-mark estimate (29)–(30)](screening.md#finite-matrices-at-logarithmic-spin-cutoff) bounds the discarded part in Schatten norm by the corresponding unmarked tail times the polynomial source norm (with the square root of the tail for a single discarded leg). Telescoping the $N$ steps in the ordered trace, using Hölder and then the same projection for the one-point and vacuum traces, costs only a further polynomial. Enlarging $A_D$ absorbs these factors, including both powers of $g^{-1}$. Apply the one-point estimate before subtracting its square to form the connected even correlation. This supplies each entry of the two time tests on the running trajectory; the absolute error does not give a relative estimate at a vanishing source norm or control its limiting Ward defect.

**What mass these soft sources test.** Now allow any common dimensionless Wilson mass $|m|\le1/2592$. For each fixed even $M=N\ge10$, the central Pfaffian stays positive on the entire mass interval, and the two-row minors and their derivatives are bounded there. Thus the fixed-period residue proof applies at this mass. The same axial pair has midpoint limiting physical frequencies $0,2NE_b$ in the even channel and $N|E_b-E_f|,N(E_b+E_f)$ in the odd channel, with equal weights in either pair. Indeed the formula for the reflected positive spin residues uses $\sin^2 k_1>0$ at either sign of $m$; both signs of the gauge thermal rate still have equal weight. Coincidence $E_b=E_f$ puts the odd lower frequency at zero, leaving the two atoms distinct within each individual law. For weak-coupling convergence of these frequency laws one uses (62) with the appropriate quadratic annihilator for that mass: the proof uses only its two distinct roots *within* each channel. Equivalently the first four time differences and the square of the annihilator converge by the chart estimate, for each fixed box. Consequently
$$
 \lim_{g\downarrow0} W_1(O_k,Q_\xi O_k)=N|E_f-E_b|. \tag{68}
$$
The absolute errors in matching the lower and upper atoms are equal, which gives (68).

For the fixed Fourier label $j>0$ write $p=2\pi j$, so $k_1=p/N$. On the axial pole with $b=1+m+q/2$ the exact formulas are
$$
 2b(\cosh E_f-1)=(m+q/2)^2+\sin^2 k_1,\qquad
 2b(\cosh E_f-\cosh E_b)=m^2-q^2/2 .
$$
If $N m_N\to z\in\mathbb R$, then $N^2q\to p^2$, $NE_b\to p$ and $NE_f\to\sqrt{p^2+z^2}$. Thus (68) tends to $\sqrt{p^2+z^2}-p$. Conversely if (68) tends to zero, then $NE_f\to p$. The first pole equation and the upper and lower bounds on $b$ first imply $m_N\to0$, then $N^2(m_N+q/2)^2\to0$. Hence this ordered physical frequency test converges to equality if and only if $N m_N\to0$.

If $N^2m_N\to\mu$, both $N E_b$ and $N E_f$ tend to $p$. The mean value theorem in the second pole equation, or integration of $\sinh$ between the two energies, gives
$$
 \lim_{N\to\infty}N^2\lim_{g\downarrow0}
 W_1(O_k,Q_\xi O_k)
 =\frac{|\mu^2-p^4/2|}{2p}. \tag{69}
$$
All period limits here use even $N$. At two Fourier labels $j$ and $2j$ use the same mass at each $N$ and minimize the larger of the two distances in (68). Multiplying this minimum by $N^2$ gives a limit of $5p^3/4$. In fact an asymptotically minimizing sequence has bounded scaled error, by the trial mass zero. For its first momentum, $|E_b-E_f|\le C N^{-3}$ forces $|\cosh E_b-\cosh E_f|\le C' N^{-4}$. The second pole equation gives bounded $N^2|m_N|$. On a convergent subsequence of these signed scaled masses (69) reduces the minimum to
$$
 \min_{u\ge0}\max\left\{
       \frac{|u-p^4/2|}{2p},\frac{|u-8p^4|}{4p}\right\}
 =\frac{5p^3}{4},\qquad u=3p^4. \tag{70}
$$
Here $u=\mu^2$. Between the two zeros the first affine error increases and the second decreases; they cross at the stated $u$, and points outside the interval have larger maximum. Taking $m_N=\sqrt3\,p^2/N^2$ for sufficiently large $N$ attains the limiting infimum, as does its negative. Equation (70) permits arbitrary mass sequences in the allowed interval. It measures a dispersion correction of order $N^{-2}$ in physical units after the inner compact weak-coupling limit. The nonperturbative critical mass at running coupling remains undetermined.

At each sufficiently large finite $N$ the two-mode minimum in (68) has a unique mass. For $x>0$ compare masses $+x$ and $-x$ in the exact pole difference. Its numerator is unchanged and its positive denominator is strictly larger at $+x$. Strict monotonicity of $\cosh$ on positive energies shows that each nonzero absolute energy error decreases. At least one of the two momenta is mismatched. For $m\ge0$ the function $\cosh E_f$ has derivative $(b^2-1-\sin^2 k_1)/(2b^2)>0$, since the numerator at $m=0$ is $q^2/2$. The first and second modes match at their respective positive masses $q_j/\sqrt2$ and $q_{2j}/\sqrt2$, where $q_l=4\sin^2(\pi l/N)$ for the indicated spatial Fourier labels $l$. For sufficiently large $N$ both masses are inside the allowed interval in this order. Between them one mismatch increases strictly and the other decreases strictly; outside them both improve by moving toward the interval. Their unique crossing is the exact minimizing mass, determined by
$$
 E_f(j,m)+E_f(2j,m)=E_b(j)+E_b(2j),
 \qquad q_j/\sqrt2<m<q_{2j}/\sqrt2 . \tag{71}
$$
In this equation each energy is evaluated at the indicated spatial Fourier label. Thus the exact minimizer has $N^2m\to+\sqrt3\,p^2$. The opposite mass sign in (70) attains the same leading coefficient only in the limit.

For $j=1$ interval evaluation of the two sides of (71) gives the following enclosures for the exact positive optimizer:
$$
 \begin{aligned}
 166931455937888 &<10^{18}m_{640}<166931455937889,\\
 65209634306705 &<10^{18}m_{1024}<65209634306706 .
 \end{aligned}
$$
The replay evaluates the signed difference at both rational endpoints and checks that each interval lies strictly between the two individual matching masses.

[Independent compact-residue, spin and transfer review](thermal_pole_filter_review.md) · [Executable finite-period checks](verify_time_ghost.py)
