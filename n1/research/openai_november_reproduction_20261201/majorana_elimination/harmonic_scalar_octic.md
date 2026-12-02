# The two harmonic scalar Ward rows at quadratic coupling

Wilson–Majorana B08, [#107][issue], input [5f627825][input]. Human operator Li Botao. Calculation by OpenAI Codex. At zero bare mass the [quadratic coefficient][residue] contains a degree-eight constant-link insertion. We evaluate it in both physical scalar spin rows, including its original signed vacuum density. Use the same marked density as in the [November QCD transport][qcd] and the common partition of the [November SU(5) reading][su5].

Let $N$ be the fixed compatible period, $V=N^4$ and $j$ the time separation in lattice steps. Use $C_1=N^4c_1/g^2$ and $E_1=N^4e_1/g^2$ for the [full and electric clover scalar rows][canonical]. For $1\le j\le N-1$ their **harmonic** contributions to the $g^2\log(8V/g^2)$ coefficient of the raw rows in leading-vacuum units are
$$
\begin{aligned}
 C_1:\quad &\frac{N-2j}{4N^4}
 \left[-23+2N^2\,\frac{\partial_{\theta_0}^2-\partial_{\theta_1}^2}{2}
      \log(J_0 p_m)(0)
       +\frac23(N^2+2Nj-2j^2+2)\right],\\
 E_1:\quad &\frac{N-2j}{4N^4}
 \left[-\frac{77}{4}+4(N^2+2Nj-2j^2+2)\right].
 \tag{1}
\end{aligned}
$$
Here $J_0p_m$ is the central Haar and normal Gaussian density times the original antiperiodic Pfaffian. Each derivative is along a single physical holonomy angle in a fixed color direction, with its value given by [the original vacuum Hessian][density]. Spatial axes have identical Hessians.

## The constant-link inverse and four-leaf clover

Put $z=e^{iu}$ for an antiperiodic temporal frequency $u$. The spatial sink sum selects zero spatial momentum. With $p_\mu$ the quaternion vector of the constant link on axis $\mu$, the oriented clover in plane $\mu\nu$ is exactly
$$
 4\sqrt{1-|p_\mu|^2}\sqrt{1-|p_\nu|^2}\,(p_\mu\times p_\nu)
$$
in the source orientation. To verify it, multiply the four cyclic rotations of the commutator word as quaternions and add their vector parts. Rotating the two column vectors to $(a,0,0)$ and $(b,c,0)$ gives the sum $(0,0,8ac\sqrt{1-a^2}\sqrt{1-b^2-c^2})$. The four-leaf source factor is $1/2$. Simultaneous reversal of the cross-product orientation cancels in the two insertions.

For the homogeneous jet substitute $p\mapsto sp$. For this paragraph $s$ extracts Taylor coefficients only. In lattice units the zero-spatial-momentum Wilson matrix is
$$
 D_W=4I-\frac12\sum_{\mu\;\mathrm{axes}}
 \big[(I-\gamma_\mu)z_\mu R_\mu+(I+\gamma_\mu)z_\mu^{-1}R_\mu^T\big],
 \qquad (z_0,z_1,z_2,z_3)=(z,1,1,1).
$$
With $J_\mu y=p_\mu\times y$, the adjoint link is
$R_\mu=I+2s\sqrt{1-s^2|p_\mu|^2}J_\mu+2s^2J_\mu^2$. Changing all $J_\mu$ signs gives the same even-degree coefficient. The constant inverse acts by $z/(z-1)$ and $-1/(z-1)$ on the two $\gamma_0$ eigenspaces. The three nonconstant Wilson coefficients through degree four are read from $R_\mu$; the fourth is zero. For each plane take its Clifford product $\gamma_\mu\gamma_\nu$ times its clover color vector. Sum all planes at the probe, all planes at the full sink and the three temporal planes at the electric sink. The ordered scalar contraction uses minus the spin trace with the color slots contracted across the inverse. [Physical spin order][residue]

Extract the common factor $4$ from each clover and keep its square roots. Before multiplying the vacuum, the degree-eight differential functional in equation (2) of [the residue formula][residue] gives the following exact functions of $x=1/\sin^2(u/2)=-4z/(z-1)^2$:
$$
 \text{full}:\quad -\frac{117}{8}-23x+2x^2,\qquad
 \text{electric}:\quad -\frac{197}{16}-\frac{77}{4}x+12x^2 .
 \tag{2}
$$

Here is a finite polynomial proof of (2). For each monomial of the degree-eight differential operator, replace each derivative by the centered difference $[f(p+e)-f(p-e)]/2$ along that component unit vector $e$. On a homogeneous polynomial of degree eight the product of eight such differences is the derivative exactly: every excess differentiation kills the polynomial. At each resulting integer point, collect the coefficient of $s^4$ in the signed contraction after removing $s^2$ from each clover. Starting with the free inverse, four applications of the coefficient recurrence suffice. For the Taylor coefficients of the solution of $D_W Y=\mathrm{probe}$, multiply each source coefficient minus the convolution of preceding solution coefficients with the positive-degree Wilson coefficients by the free inverse. Take the signed trace with the complete sink polynomial. All products are finite.

The rational functions so obtained become polynomials of degree at most 13 after multiplication by $z^4(z-1)^5$: up to four Wilson vertices each have Laurent powers from $-1$ to $1$, and up to five free inverses have numerator degree at most one over $z-1$. Terms with fewer inverses acquire the missing powers of $z-1$. The same degree bound holds for (2). The [exact checker](check_harmonic_scalar_octic.py) evaluates both sides at the fourteen distinct integers $2,\ldots,8,-1,\ldots,-7$. It uses integer matrix products and rational comparison. Combining points with equal color Gram matrix is exact by color invariance and the even total degree. The code realizes the four Euclidean Clifford generators on eight real components and divides the spin trace by two. This gives the four-component trace of every Clifford word.

## Vacuum density and the time reading

The density has no odd terms under simultaneous coordinate reflection. Its quartic jet multiplies the free scalar inverse, whose time Fourier transform at $m=0$ has only a contact at $j=0$. At degree six, after the two factors $4$ have been extracted, the spin coefficient for the triangle tensor of [the signed trace][residue] is $4(1/2)^3x=x/2$ in lattice units. Each first adjoint variation in quaternion coordinates carries a factor of two. The separated triangle uses two such variations. The residual diagonal terms are time contacts. Multiplying by the isotropic part of the quadratic density gives zero in each separated scalar row. The squared temporal-column weight has angular residue $+1$ in the full signed row and zero in the electric row. Since $\theta_\mu=2N\arcsin(|p_\mu|)$ on each single-axis line, the additional full-row symbol at separated time is exactly
$$
 2N^2\,\frac{\partial_{\theta_0}^2-\partial_{\theta_1}^2}{2}
      \log(J_0p_m)(0)\,x.
$$
This accounts for every density term at this degree. Returning the two clover factors and the canonical row multiplier converts (2) into a raw coefficient with overall factor $16N^4/(8V)^2=1/(4N^4)$.

For the antiperiodic discrete Fourier average at $j$ the symbol $x$ gives $N-2j$ for $0\le j\le N$. The symbol $x^2$ gives $(N-2j)(N^2+2Nj-2j^2+2)/3$. Indeed applying the centered negative second difference to the latter cubic gives four times $N-2j$ in the interior and $4N$ at the origin under antiperiodic extension. The antiperiodic difference operator is invertible. The constant terms in (2) are time contacts. This proves (1) including the adjacent readings required for the centered Ward derivative.

At the physical separation $j=N/3$, multiply the two coefficients in (1) by $N$. The respective limits along compatible periods are
$$
 \frac{13}{162}+\frac{d_t-d_s-2/3}{6}<0,
 \qquad \frac{13}{27}>0 .
 \tag{3}
$$
Here $d_t,d_s$ are the temporal and spatial nonzero winding coefficients of the original vacuum. Their [signed combination][residue] lies between $-0.73102338595296417919$ and $-0.73102338595296417918$. For the centered differences multiplied by $N$ in the source convention, the corresponding limits after the same outer multiplication by $N$ are $-4/9-(d_t-d_s-2/3)$ and $-8/3$. They follow from the exact centered differences $-2$ and $4j(j-N)$ of the two antiperiodic kernels. Thus these scalar harmonic terms and their scaled differences are $O(N^{-1})$ in the canonical raw-row coefficient.

## Projection of the entire constant-link term on the mass

The fourth quaternion derivative of the relative vacuum density at the center is bounded by $C N^4(1+\log N)$ in every unit tensor direction. Here and below $m=0$. To prove the estimate, differentiate its logarithm at the identity before exponentiating. In the additive Coulomb slice the density is the product of the Haar factors, the slice Jacobian, the inverse square root of the mean-zero transverse Hessian determinant, the Pfaffian and the twelve-dimensional change from constant link logarithms to $p$. The logarithmic derivative of the last factor is bounded. The Haar logarithm has $O(V)$ fourth derivative. For the remaining determinants, all differentiated matrices at a constant field preserve the Fourier blocks. [Gauge density, equations (2)–(3)][gauge]

* The free transverse Hessian on a nonzero periodic momentum $q$ is a constant multiple of $|\widehat q|^2 I$. Its first derivative in a constant quaternion direction is $O(|\widehat q|)$: the unprojected Fourier symbol is a finite trigonometric polynomial with uniformly bounded first momentum derivatives, and the value of this field derivative at $q=0$ vanishes since the constant Wilson action starts at degree four. Projecting onto the fixed transverse subspace preserves the bound. All higher field derivatives through four are bounded uniformly by locality of the plaquette action and smoothness of its link coordinates.
* The field-dependent part of the slice Jacobian on mean-zero sites is the determinant of $d^*\mathcal L(u)d_U$ from [the slice computation][gauge], where $d$ is the ordinary lattice gradient, $\mathcal L$ the inverse tangent of the exponential link coordinate and $d_U$ the gauge-orbit differential. Its undifferentiated block at zero is $d^*d$. Every positive field derivative is $O(|\widehat q|)$ because the leftmost $d^*$ supplies that factor and the other two factors and their derivatives are bounded.
* The free thermal Wilson inverse has norm at most $C/|q|$ for centered $q$ in the Brillouin zone. The positive field derivatives of the Wilson matrix are bounded. The Pfaffian has a smooth local logarithm at the center, with twice its derivatives equal to those of the Dirac determinant.

In the fourth log-determinant derivative, each order-$k$ matrix derivative preceded by the undifferentiated inverse costs at most $C_k|q|^{-k}$ for $0<|q|\le1$. This follows for the Hessian at $k=1$ from its first-derivative zero and at $k\ge2$ from the inverse-square bound. For the other two matrices the single inverse costs just one net inverse momentum after differentiation. Every block has bounded dimension. Summing $C|q|^{-4}$ on dyadic shells from the periodic or thermal first momentum to one costs $C V(1+\log N)$, since a shell of radius $r\ge c/N$ has at most $C(Nr)^4$ momenta. The other modes cost $O(V)$. This proves the logarithmic fourth-jet bound. The first derivative vanishes. The Hessian is $O(N^2)$ in quaternion coordinates by [the vacuum calculation][density], and its square in the fourth derivative of the density costs $O(N^4)$.

For the constant-link *vector* spin rows and their centered time differences multiplied by $N$, the degree-eight coefficient in leading-vacuum units is therefore $O(1+\log N)$. Indeed, after taking out both clovers, an inverse jet of order $k=2,4$ contains at most $k+1$ thermal inverses. Its normalized one-dimensional time sum has absolute bound $C N^k$ by $|u|^{-k-1}$ and the antiperiodic spacing. The scaled time difference inserts $N\sin u$ and costs the same $C N^k$ for these $k$. The order-zero vector inverse has a bounded separated Fourier coefficient: its only nonconstant symbol is proportional to $(z+1)/(z-1)$, whose antiperiodic Green function is constant in the interior. Its scaled difference at $j=N/3$ is zero. The clover coefficients in quaternion variables are bounded. The relative density jets entering at orders zero, two and four have bounds $1,C N^2,CN^4(1+\log N)$ just proved. The fixed degree-eight differential functional and the canonical factor $1/(4V)$ give the assertion for both vector rows. Odd total-degree terms of either clover product or density are absent; the inverse jets multiplying them at this even total degree are even.

Let the harmonic part of the mass coefficient mean the contribution of the third term in equation (2) of [the central residue][residue] to equation (3) there. This contribution is unambiguous in that specified central chart and density convention. The scaled quotient has numerator $\dot C_1\dot E_2-\dot C_2\dot E_1$ and denominator $C_1\dot E_1-C_2\dot E_2$, where the dot is $N$ times the centered difference. At $m=0$ the ordered scalar rows and their dotted rows are $O(N^{-3})$. In [the ordered limit][canonical], the vector row $C_2\to b+2H>0$, $\dot E_2\to-R<0$ and $\dot C_2\to-2R$. The denominator stays bounded away from zero. In its differential each variation of a vector row is multiplied by an ordered scalar of order $N^{-3}$ or by the ordered scaled mass of the same order. The resulting $O(N^{-3}(1+\log N))$ vanishes after multiplication by $N$. The term differentiating the denominator against a scalar variation also vanishes there, since the ordered scaled mass is $O(N^{-3})$.

The only surviving scaled terms are the variations of $\dot C_1,\dot E_1$ in (3). Restoring the $1/N$ of the measured mass gives
$$
 \lim_{\substack{N\to\infty\\3\mid N}}N^2
 \big[\text{harmonic part of the measured }g^2\text{ coefficient at }m=0\big]
 =\frac{d_t-d_s-2/3-44/9}{b+2H}.
 \tag{4}
$$
At $j/N=1/3$ the source kernels have $b=18$ and $H=12\sum_{n\ne0\;\mathrm{momenta}}q\cosh(q/3)/\sinh q$. Hence $b+2H$ is twelve times the neutral norm $\mathcal N$ in the [winding certificate][norm]. Using its enclosure and the interval in (3), the right side of (4) lies strictly between $-0.134396732336060$ and $-0.134396732336057$. The fixed-period extraction precedes this cutoff limit. The ordinary quartic and nonzero-momentum Gaussian terms of the measured $g^2$ coefficient and the running-coupling remainder remain open.

## Uniformity in the ordered critical mass window

The limit (4) holds uniformly with the bare mass replaced by $m=\mu/N^4$ for $|\mu|\le M$, for each fixed finite $M$. In the harmonic term only, hold the vacuum density at this mass and replace the marked constant-link inverse by its zero-mass inverse. At the identity the thermal Wilson inverse on the full four-dimensional grid satisfies $\|G_m(q)\|\le C_M/|q|$ on the centered zone. Near zero this follows from the squared sine sum, and away from zero the Wilson term excludes the doublers. The same fourth-jet vacuum proof above thus holds on this window. Its quadratic coefficients in physical angles converge uniformly there by [the vacuum Hessian estimate][density].

On the one-dimensional marked line the resolvent identity gives $\|G_m(u)-G_0(u)\|\le C_M |m|/|u|^2$. The positive quaternion derivatives of the Wilson matrix are independent of the mass. In the order-$k$ marked inverse jet, $k=0,2,4$, replacing the mass on each inverse in turn costs at most $C_M |m|\,|u|^{-k-2}$ for $|u|\le1$. The normalized thermal sum is at most $C_M|m|N^{k+1}$. In the dotted rows the factor $N|\sin u|$ gives the same bound for $k=2,4$ and at most $C_M|m|N(1+\log N)$ for $k=0$. The region $|u|>1$ obeys these same sum bounds. After the fixed clover and octic contractions multiply by the vacuum jets of orders zero, two or four and divide by $4N^4$. The maximum error for any harmonic canonical row or its dot is then
$$
 C_M |m|N(1+\log N)^2\le C_M M N^{-3}(1+\log N)^2=o(N^{-1}).
$$
For the zero-mass marked line with this still-massive density, the density quartic multiplies the scalar contact and its quadratic anisotropy has the same uniform limit. The [ordered estimates][ordered] give $O_M(N^{-3})$ for the scalar rows and their dots throughout this window, and the vector limits and positive determinant margin used in (4) hold uniformly there. This proves the claimed uniform projected limit. The fixed-period $g\downarrow0$ extraction still precedes $N\to\infty$.

[ordered]: ../../stage45_ordered_physical_ward_20261128/ordered_ward_next_coefficient.md

[gauge]: ../../stage45_ordered_physical_ward_20261128/ward_pure_gauge_polarization.md
[norm]: check_limiting_ward_center.py

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5f627825fbe58f7bf55b867194d4bafb9722bc42
[residue]: compact_ward_quadratic_residues.md
[density]: compact_ward_fractional_bound.md
[canonical]: ../../stage45_ordered_physical_ward_20261128/ordered_ward_physical_window.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77

Distinct internal OpenAI Codex reviewers `scope_review` and `transfer_review` checked the Wilson jets and projection. The former checked the clover directly from four quaternion words and verified the Fourier and determinant estimates. The latter checked both symbols on fourteen frequencies with a separate four-spin finite-field calculation and reviewed the uniform critical-window extension. Run `python3 -IB check_limiting_ward_center.py` and `python3 -IB check_harmonic_scalar_octic.py` with the repository dependencies.
