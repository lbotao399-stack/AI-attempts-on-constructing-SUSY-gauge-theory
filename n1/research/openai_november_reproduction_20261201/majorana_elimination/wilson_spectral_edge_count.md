# Counting both Wilson spectral edges at fixed negative mass

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [332f34f8][input]. The [earlier Wilson counting theorem][old] takes the singular threshold to zero with a finite ratio of valence mass to threshold. Here the threshold approaches the nonzero minimum of the flat Wilson spectrum. This determines the incremental price of the [physical clipped source bound](physical_clipped_source_locality.md) close to the fixed negative B08 endpoint.

Let $E$ be the original Wilson plaquette energy, $V=N^4$, $\beta=4\log N$, $|m|\le1/2592$, $H=\gamma_5D_m$, and $W=\operatorname{Re}D_0$. Use the original thermal seam. Let $N_a$ count the singular pairs at most $a$ once per Majorana pair. If $w\downarrow0$, $w\sqrt\beta\to\infty$ and $E\le C_0 V/\beta$, then uniformly over these fields and masses,
$$
 \frac{N_{\sqrt{m^2+w}}}{Vw^2}
   -\frac{3}{16\pi^2(1+m)^2}\longrightarrow0.                         \tag{1}
$$
If $w/m^2\to0$, the counts with strictly positive and strictly negative eigenvalues of $H$ each have half the coefficient in (1). This includes $m=-1/2592$. A kernel contributes to the total count in (1). The count is a spectral observable on each gauge field.

## The kinetic count on the same fields

Write $\omega(p)=\sum_{\mu\ \mathrm{axes}}(1-\cos p_\mu)$ for the flat symbol of $W$. Its covariant heat kernel is dominated in block norm by the ordinary periodic scalar heat kernel, by the nearest-neighbor walk expansion including the spin seam. The complementary lower bound uses the [transported packets][old]. For completeness, take a real bump on a cube of radius $l=\lfloor\beta^{1/4}\rfloor$, normalized in $\ell^2$ with first shift differences of norm at most $C/l$ and supremum at most $C/l^2$. A product of four discrete tent functions has these properties. Multiply a flat spin-color plane wave by the bump, translate the root to $x$, and transport it in the coordinate-ordered tree frame of the cube, including the seam on its collar. For each of the twelve initial coordinate vectors the result is a unit packet. Summing its rank-one projections over roots, thermal momenta and the twelve coordinates, with factor $1/V$, gives the identity. Fourier orthogonality eliminates distinct sites and the squared translated bumps sum to one.

For one fine bond in the bump, the frame error is a sum of at most $Cl$ plaquette chords, obtained by moving the bond through the coordinate path. Its squared norm is bounded by $Cl$ times the sum of their squared chords. For each offset from the packet root, averaging this bound over all roots costs $Cl^2 E/V$ because each face occurrence of a given orientation is translated uniformly. The squared adjoint chord is at most eight times the fundamental Wilson defect. Summing against the translated bump squares costs no volume factor. In the Wilson bond form, Minkowski for the direct sum over roots, sites and axes bounds the square root of the root-averaged packet energy at momentum $p$ by
$$
 \sqrt{\omega(p)}+C(l^{-1}+l\sqrt{E/V}).
$$
The first error is the shift difference of the bump. Scalar spectral Jensen in the packet and then over roots bounds the normalized heat trace below by the thermal momentum mean of $\exp[-t(\sqrt{\omega(p)}+C(l^{-1}+l\sqrt{E/V}))^2/w]$, times twelve, for $t>0$. The periodic heat majorant gives the upper bound with flat $\omega(p)$ and no error. At $p=\sqrt w\,y$ the energy error in the square root divided by $\sqrt w$ tends to zero uniformly for bounded $y$. The rescaled mesh tends to zero. For the lower bound take growing fixed balls in $y$ after the limit, and for the upper bound use $\omega(p)\ge c|p|^2$ in the centered zone. Hence
$$
 \frac{\operatorname{Tr} e^{-tW/w}}{Vw^2}\longrightarrow
 \frac{12}{(2\pi)^4}\int_{\mathbb R^4}e^{-t|y|^2/2}\,d^4y
 =\frac{3}{\pi^2t^2}.
$$
The rescaled nonnegative spectral measures consequently converge on compact energy intervals. Indeed their exponentially tilted versions have bounded mass and uniformly small tails by the trace bound at half the tilt; their Laplace transforms determine the unique limit. Its counting function is continuous, giving
$\operatorname{rank}\mathbf1_{W\le bw}/(Vw^2)\to3b^2/(2\pi^2)$ for each $b>0$. This holds along every allowed field sequence. Monotonicity extends it to $b$ tending to a strictly positive limit.

## The Wilson square and the two signs

Use the onsite curvature potential $V(x)$ in the [Wilson-square and rank proof][square]. Its squared sum is at most $CE$. As quadratic forms,
$$
 m^2+2(1+m)W-V(x)\ \preceq\ H^2\
 \preceq\ m^2+2(1+m)W+W^2+V(x).
$$
For the upper inequality in that proof's expansion the sum of scalar anticommutators is $W^2-\sum_{\mu\ \mathrm{axes}} W_\mu^2\preceq W^2$, where $W_\mu$ is the single-axis Wilson term. The remaining spin commutators are bounded in absolute form by the stated curvature potential. The mass shift contributes exactly $2mW+m^2$.

Fix $0<\epsilon<1/4$. The cited dimension-four Cwikel–Lieb–Rozenblum bound gives $\operatorname{rank}\mathbf1_{\epsilon W-V(x)\le0}\le C_\epsilon(1+E)$. Its application uses $W+N^{-2}I$ with potential $V(x)/\epsilon+N^{-2}I$ and $VN^{-4}=1$. Discard this rank in the lower square inequality and apply min–max. The resulting upper count of individual states below $m^2+w$ is the kinetic count at $w/[2(1+m)-\epsilon]$ plus $C_\epsilon(1+E)$.

Conversely use the spectral projection $P$ of $W$ up to $(1-\epsilon)w/[2(1+m)]$. The diagonal block of $P$ has norm at most $Cw^2$ by the heat majorant and $N^2 w\to\infty$. Hence $\operatorname{Tr}(P V(x) P)\le Cw^2\sqrt{VE}$. Remove from $\operatorname{ran}P$ the spectral subspace of this compression above $\epsilon w/2$, of rank at most $Cw\sqrt{VE}/\epsilon$. In the remaining subspace the upper square inequality gives $H^2\le m^2+(1-\epsilon/2)w+Cw^2$ in form. Both rank losses divided by $Vw^2$ vanish. Apply the kinetic limit, send $\epsilon$ to zero and divide by two for paired multiplicity. This proves (1).

Both projections in this lower comparison commute with chirality and have identical dimensions in each chiral half because $W$ and $V(x)$ are spin scalars. Take one such trial half of chirality $\eta=\pm1$. For a unit vector $u$ in it,
$$
 \|(H-\eta m)u\|^2=\|D_0u\|^2\le8\langle u,Wu\rangle\le Cw .
$$
Indeed $4I-D_0$ is the sum of four unitaries, each a pair of complementary spin projections times opposite link shifts. Squaring its norm bound of four gives $D_0^\dagger D_0\preceq8W$. Let $P_{\rm wrong}$ project onto eigenvalues of sign opposite to $\eta m$, including zero. Its expectation on this trial half is at most $Cw/m^2$. Apply min–max instead to $H^2+2wP_{\rm wrong}$. Its added trial cost is $O(w^2/m^2)=o(w)$. Wrong-sign states counted through $m^2+w$ must satisfy $H^2\le m^2-w$; their number is at most $C(1+E)$ by the same curvature split at $w=0$ (at positive mass accretivity also excludes this band). This proves the half-sized lower count for each strict sign, and the total upper count gives equality at leading order. Each signed eigenvalue has even multiplicity by the skew characteristic polynomial.

At fixed $m=-d$ this also tests the chirality of the actual eigenvectors. Let $Q$ project onto $H^2\le m^2+w$ and let $n$ be its full rank. Tracing the lower square estimate gives $2(1+m)\operatorname{Tr}(QW)\le wn+C\sqrt{nE}$ by Hilbert–Schmidt Cauchy–Schwarz. For each normalized eigenvector of nonzero eigenvalue $\lambda$ in this band, its component of chirality opposite to $\operatorname{sgn}(m\lambda)$ costs at least $m^2$ times its squared norm in $\|(\lambda-m\gamma_5)u\|^2=\|D_0u\|^2$. The bound $D_0^\dagger D_0\preceq8W$ and (1) show that the sum of these wrong-chirality weights divided by $n$ is at most $C_d(w+1/(w\sqrt\beta))$, which tends to zero. The zero eigenspace itself has relative rank tending to zero by the curvature-rank estimate.

The energy restriction holds with probability at least $1-e^{-cV}$ for large enough fixed $C_0$ under the original absolute Pfaffian law and each physical clipped law, uniformly for thresholds at most one. This follows by exponential Markov at half stiffness and the positive partition ratio bound used in [the clipping pressure](physical_clipping_pressure.md). At fixed negative mass the [original positive and negative Pfaffian sectors](fixed_sector_absolute_pressure.md) each have absolute probability at least $e^{-o(V)}$. Conditioning on either sign, or on any fixed inertia sector from that result, therefore preserves (1) and the two signed counts in probability and in mean. For the latter the normalized count everywhere is at most $6/w^2$ and the complement of the energy restriction has exponentially small probability. This statement compares separate positive conditional laws; the physical signed mean additionally depends on their relative weights.

## Integrating the edge at its physical threshold

The clipped partition $Z_{\rm clip}(a)$ is defined by the product of $\max(a,\sigma_i)$ over the physical singular pairs. Its right logarithmic derivative in $a$ equals the clipped expectation of $N_a$; this is a derivative with respect to $\log a$. One-sided differentiation under the finite compact gauge integral suffices at any positive $a$. For fixed $m=-d<0$ and the same $w$ as in (1),
$$
 \lim_{N\to\infty}
 \frac{\log[Z_{\rm clip}(\sqrt{d^2+w})/Z_{\rm clip}(d)]}{Vw^3}
 =\frac{1}{32\pi^2d^2(1-d)^2}.                                         \tag{2}
$$
Write the logarithm as the integral of the expected count at $\sqrt{d^2+u}$ against $du/[2(d^2+u)]$ on $[0,w]$. At $u=yw$ for each fixed $y>0$, (1) applies under that very clipped law. For domination the global rank bound gives $\mathbb E N_{\sqrt{d^2+u}}\le C(1+V/\beta+Vu^2)$ since the mean energy is at most $CV/\beta$. Dividing by $Vw^2$ yields a bounded majorant. The integral of $y^2$ gives $1/3$. Equation (2) measures the incremental cost relative to threshold $d$; the signed partition price at $d$ itself remains open at scale $N$.

Equation (2) also holds for both positive integrals restricted to either physical Pfaffian sign or to a fixed inertia sector. Indeed their weight dominates $|p|$ on that sector, whose absolute partition is at least $e^{-o(V)}Z_{\rm abs}$ by the sector theorem. At half stiffness the unrestricted uniform upper bound $e^{CV}Z_{\rm g}(\beta/2)$ still applies, so the same energy tail holds uniformly under the sector-restricted clipped laws. If only the strictly positive or only the strictly negative eigenvalue pairs are clipped from $d$ up to $\sqrt{d^2+w}$, with the other sign's threshold held at $d$, the logarithmic derivative counts just that spectral sign. Its cubic coefficient in (2) is then $1/[64\pi^2d^2(1-d)^2]$. All signs here use the original thermal operator.

On the compatible [signed subpole family][signed] take $-b/\beta\le m\le0$, $b<b_{\rm pole}$ fixed and $a\downarrow0$ with $\beta a^4/\log\beta\to\infty$. Then for the original signed partition
$$
 \lim_{N\to\infty}\frac{\log[Z_{\rm clip}(a)/Z_m]}{Va^4}
     =\frac{3}{64\pi^2}.                                                  \tag{3}
$$
At the starting threshold $c_b/\beta$ the signed theorem bounds the log ratio by $C_b e^{-c\beta^2}$. For $\rho a\le t\le a$ with fixed $\rho>0$, (1) at $w=t^2-m^2$ gives the paired count divided by $Vt^4$ tending uniformly to $3/(16\pi^2)$. From the starting threshold up to $\rho a$, the rank bound and the energy estimate bound the integrated count by $CV(\rho a)^4+C(1+V/\beta)\log(a\beta/c_b)$. Divide by $Va^4$ and send $\rho$ to zero. These calculations identify a physical spectral cost and leave the signed Ward wedge at $m=-1/2592$ undetermined.

## Which physical sources see the edge

For this section fix $m=-d<0$ and the fields and scales of (1). Put $c=2(1+m)$, $P=\mathbf1_{cW\le w}$, $X=H^2-m^2$, $Q=\mathbf1_{X\le w}$ and $n=\operatorname{rank}Q$. The full projectors satisfy
$$
 \|Q-P\|_1=o(Vw^2).                                                     \tag{4}
$$
Here $\|\cdot\|_1$ is the trace norm. To prove it restrict to the nonnegative spectral space of $X$. Its complement has rank $O(1+E)=o(n)$ by the curvature bound. Let $P'$ project onto the intersection of this space and $\operatorname{ran}P$, and $Q'=\mathbf1_{0\le X\le w}$. Their ranks differ by $o(n)$ and both are $n+o(n)$. On the kinetic subspace the upper square estimate and the diagonal heat bound give
$$
 \operatorname{Tr}(P'X)\le\operatorname{Tr}(P cW)
                  +Cnw^2+Cw^2\sqrt{VE}
                  =\operatorname{Tr}(P cW)+o(nw).
$$
The counting formulas at every $yw$, $0<y\le1$, give both $\operatorname{Tr}(P cW)/(nw)\to2/3$ and $\operatorname{Tr}(Q'X)/(nw)\to2/3$. For example the latter equals the count at $w$ divided by $n$, less the integral of the counts below $yw$ divided by $n$ over $0\le y\le1$ on the nonnegative space. Monotonicity supplies domination. On this space the trace of $(P'-Q')(X-w)$ is nonnegative, and the preceding estimates bound it by $o(nw)$. Its part on $X>(1+\epsilon)w$ is at least $\epsilon w\,\operatorname{Tr}(P'\mathbf1_{X>(1+\epsilon)w})$. The intervening annulus has rank at most $[(1+\epsilon)^2-1+o(1)]n$ by (1). Let $\epsilon\downarrow0$. The lost rank and leakage are $o(n)$, hence $\|P-Q\|_{\rm HS}^2=o(n)$ by the projection identity. Trace Cauchy–Schwarz on rank $O(n)$ proves (4).

For the positive or negative spectral part of $Q$ the same trace comparison holds with $P$ restricted to chirality $\operatorname{sgn}(m\lambda)$ for that sign of $\lambda$. Indeed its leakage out of that kinetic chiral projection is at most its leakage out of $P$ plus its wrong-chirality weight, since the kinetic and chiral projections commute. Both are $o(n)$ as proved above and the ranks match. Thus these bounds allow any gauge-dependent matrix test of operator norm at most one inside the trace.

There is an explicit position-space kernel. In the packet resolution for $W$ keep only momenta with $c\omega(p)\le w$ and call the resulting positive operator $A_w$. Then $0\preceq A_w\preceq I$, $\operatorname{Tr} A_w/n\to1$ by flat counting, and the packet energy inequality gives $\operatorname{Tr}(A_w cW)\le (2/3+o(1))nw$ by summing over the retained grid. The same excess trace argument for $(A_w-P)(cW-w)$ shows $\operatorname{Tr}[(I-P)A_w]=o(n)$. Also $\operatorname{Tr}[P(I-A_w)]=o(n)$. In the two diagonal blocks these traces equal the trace-norm errors. The off-diagonal trace norm is at most $\sqrt{\operatorname{Tr}(P A_w)\operatorname{Tr}[(I-P)A_w]}$ by Hilbert–Schmidt factorization of $A_w$. Thus $\|A_w-Q\|_1=o(n)$.

Take an integer displacement $z$ with $z\sqrt w\to\xi\in\mathbb R^4$. Translate one prescribed lattice path from $x+z$ back to $x$ at every site, of length $r=O(w^{-1/2})$, and denote its spin-seam and color transport by $U_{x\leftarrow x+z}$. The following limit is uniform in the allowed fields:
$$
 \frac1{Vw^2}\sum_{x\ \mathrm{sites}}\left\|
 U_{x\leftarrow x+z}Q(x+z,x)-w^2 I_{12}\,
 \frac1{(2\pi)^4}\int_{|y|\le1/\sqrt{1+m}} e^{iy\cdot\xi}\,d^4y
                              \right\|_1\longrightarrow0 .                \tag{5}
$$
Pinching a translated matrix to its site diagonal shows that replacing $Q$ by $A_w$ costs at most $\|Q-A_w\|_1$ in the site sum. For $A_w$ the scalar low-momentum Fourier sum $V^{-1}\sum_{c\omega(p)\le w}e^{ip\cdot z}$ multiplies the sum over bump roots of the product of the two translated bumps and their two tree transports. In overlapping packet charts use the displacement lifted along the specified path. The scalar thermal seam is carried by the transport; translated short charts give the same matrix block. The bump overlap differs from one by at most $Cr^2/l^2$ by the shift difference estimate. After transporting back, the loop for each root can be filled using at most $Cr(l+r)$ nearby faces: compare each step in its tree frame on the extended collar. Averaging over translations of that same step and root offset bounds each chord by $C\sqrt{E/V}$. The absolute bump products sum to at most one. Hence the total error in the matrix multiplier is at most $C[r^2/l^2+r(l+r)\sqrt{E/V}]=o(1)$ in site mean. The rescaled thermal Fourier sum converges to the integral in (5) since $N\sqrt w\to\infty$ and the ball boundary has zero volume.

In (5) either sign of $H$ replaces $I_{12}$ by its corresponding chiral projection, by the trace comparison already proved. At $z=0$ the scalar equals $1/[32\pi^2(1+m)^2]$. In particular a uniformly bounded site mark, including a bounded function of transported clover leaves, may be inserted before the site trace. The estimate holds also in expectation in either actual Pfaffian-sign sector. For bounded Lipschitz functions of the rescaled plaquette vectors their separate marked means are given by the [sector Maxwell limit](fixed_sector_absolute_pressure.md). Unbounded rescalings require a weighted integrability estimate.

For $|z|\sqrt w\to\infty$, using a centered periodic representative, the untransported block has mean trace norm $o(w^2)$, including a displacement of $N/3$ in time. Indeed the absolute bump overlap for $A_w$ is at most one, and its block norm is bounded by the absolute flat Fourier sum. Approximate the indicator of the rescaled limiting ball by smooth compactly supported functions with arbitrarily small grid-mean error in $w^2$ units. Riemann sums and the sphere's zero boundary volume justify this approximation uniformly in the phase. For each smooth function a discrete summation by parts in a largest coordinate of $z$ gives normalized bound $C/(|z|\sqrt w)$, using $|1-e^{2\pi i z_\mu/N}|\ge4|z_\mu|/N$ and the derivative at mesh $2\pi/(N\sqrt w)$. The trace-norm replacement cost in (4) is uniform in displacement. This statement concerns individual blocks, prior to the full spatial summation in the Ward condition.

Finally the shell $d^2\le H^2\le d^2+w$ contributes to the logarithmic bare-mass derivative of the actual Pfaffian on every invertible field. The full derivative is $\tfrac12\operatorname{Tr}(H^{-1}\gamma_5)$. In the shell, replacing $\lambda^{-1}$ by $\operatorname{sgn}(\lambda)/d$ costs $O_d(w)$ per mode, and removing the states with $H^2<d^2$ from $Q$ costs rank $o(n)$. The two sign-projected kernels in (5) have opposing chirality. Consequently the shell operator $\mathbf1_{d^2\le H^2\le d^2+w}H^{-1}\gamma_5$ differs from $P/m$ by $o(n)$ in trace norm, with inverse interpreted only on this shell. The original Majorana covariance on this shell has the additional onsite right factor $C^{-1}$, so (5) gives its mean transported block with the matrix $C^{-1}/m$. In particular
$$
 \frac{\operatorname{Tr}(\mathbf1_{d^2\le H^2\le d^2+w} H^{-1}\gamma_5)}
      {2Vw^2}\ \longrightarrow\ \frac{3}{16\pi^2 m(1+m)^2}<0.           \tag{6}
$$
Both spectral signs give the same sign of the original mass insertion. The complementary spectrum and the clover-current Ward determinant require their own estimates.

[Exact replay](check_wilson_spectral_edge_count.py). Distinct OpenAI Codex AI scope review and contributions by `transfer_review` on the transported packets, curvature rank, sign-resolved edge and both pressure limits.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/332f34f82e2713a88061efed9420bbcc72c25cb1
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[old]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/all_mass_ward_weyl_review.md#L64-L104
[square]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/wilson_curvature_singular_rank.md#L9-L54
[signed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
