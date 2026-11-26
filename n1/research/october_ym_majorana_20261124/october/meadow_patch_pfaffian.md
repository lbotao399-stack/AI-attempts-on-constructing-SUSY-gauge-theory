# Size of the exterior-saturated Majorana coefficients in one October ball

Fix a funded gauge slot with the side at least four. At its anchor take the original directional bound with threshold $t$, power $P$ and derivative order $K$. For the original thermal Wilson matrix $D_W(m)$, retain $2q$ of the spin and color coordinates, all supported on the same set of sites. Saturate the complementary variables in their original Berezin orientation. The coefficient equals the signed principal Pfaffian of $C D_W(m)$ times the fixed unit-modulus charge normalization. Let $d$ bound the distance to the anchor of every stored link origin entering the principal block. [Wilson matrix and orientation](../../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md) · [October directions and healthy-field tests](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean#L113-L167)

**Row estimate.** At the diagonal site the squared norm of a full matrix row is $(4+m)^2$. In each of the four coordinate directions, the two shifted sites are distinct. The forward and backward spin matrices are $C(1-\gamma_\mu)/2$ and $C(1+\gamma_\mu)/2$ up to signs. The two spin projectors are orthogonal and add to the identity, and the adjoint link and its inverse are unitary. The two squared row norms therefore add to one in each direction. Different directions occupy distinct sites. Restriction to the retained columns decreases every row norm. Hadamard's determinant bound and the square identity for the Pfaffian give

$$
 |\operatorname{Pf}((C D_W(m))_{\rm retained})|
 \le [(4+m)^2+4]^{q/2}.
$$

For $k\ge1$ ordered October directions, give each successive left increment its own complex argument $z_j$. The physical color norm bounds the adjoint generator norm by $2t(1+d)^P$ at every relevant link. The norm of an exponentiated skew-Hermitian generator at complex argument $z_j$ is bounded by the exponential of its norm times $|\operatorname{Im} z_j|$. This holds also for its inverse, in reversed order. Thus each shifted color matrix has norm at most $\exp(2t(1+d)^P\sum_{\substack{1\le j\le k\\\mathrm{increments}}}|\operatorname{Im} z_j|)$. The same estimate applies to each color row. Multiplying the original row bound by this exponential bounds the complex row norms, including the diagonal entry. The complexified principal matrix is skew because the adjoint inverse is its algebraic transpose. Its Pfaffian is entire in all increments. On a polydisk of common radius $r>0$ the mixed derivative with one differentiation per variable has absolute value at most

$$
 [(4+m)^2+4]^{q/2}\,r^{-k}\exp\big(2qt(1+d)^Pkr\big).
$$

The mixed derivative in the prescribed order equals the real ordered derivative in the October definition. For $q>0$ choose $r=[2qt(1+d)^P]^{-1}$. Every order $0\le k\le K$ is therefore bounded by

$$
 [(4+m)^2+4]^{q/2}\,[2\mathrm e q t(1+d)^P]^k.
$$

The empty Pfaffian equals one. The bounds hold for every background, including singular ones, and for compact site-gauge averages of a coordinate minor. For a product with an original regular slot of majorant $w_i$, distributing the ordered derivatives between its two factors gives the majorant $w_i[(4+m)^2+4]^{q/2}[1+2\mathrm e q t(1+d)^P]^K$. For a patch in the funded radius $B=\lceil(\log x)^2\rceil$ at reference inverse coupling $x$, the [paid directional estimate](funded_wilson_minor_jets.md) gives $Kqt(1+B)^P\to0$ uniformly over those patches, since $q\le6(2B+1)^4$. This removes the factorial number of matchings from the cofactor estimate at the actual increasing derivative orders.

**An attaining family for the size obstruction.** Suppose the side is at least $2B+2$. In the coordinate cube $[-B,B]^4$ about the anchor there are $(2B+1)^4$ sites. On each coordinate interval the sum of the alternating signs is $(-1)^B$, hence in four dimensions the even parity class has exactly $[(2B+1)^4+1]/2$ sites. No two of them are nearest neighbors, including across the periodic seam. Retain all twelve coordinates precisely on this class and saturate every other site by its sixth scalar mass-source coefficient. The retained operator is block diagonal with one copy of $(4+m)C$ at each retained site. The normalized scalar coefficient is exactly

$$
 (4+m)^{3[(2B+1)^4+1]}.
$$

This gauge-invariant constant is paid at derivative order zero. The declared support fits in one native radius-$B$ ball and has cover number one. On any funded sequence with $m\to0$, $B\to\infty$ and side at least $2B+2$, the logarithm of the largest ordered derivative supremum over individual raw principal coefficients in this ball, divided by $(2B+1)^4$, has lower limit at least $3\log4$ and upper limit at most $3\log20$. The upper bound uses $q\le6(2B+1)^4$ and the preceding bound once $2\mathrm e q t(1+B)^P\le1$. A fixed loss in the support exponent changes the price for these scalar examples only by the exponential of that loss. Thus the raw unsuppressed coefficient family has no volume-independent multiplier at this support price. The missing physical input concerns the weighted or connected source hierarchy after the next integration.

**All patch coefficients on a flagged field.** At the finest level of a funded history, $\beta$ is the actual bare stiffness in $[x/2,2x]$. Let $X$ be a ball of radius $d\le(\log x)^a$ with fixed $0<a<9$, and let $s$ count its sites. Saturate its exterior as above and allow every coordinate insertion inside. Their number is at most $2^{12s}$. Assume $m$ lies in a fixed bounded interval. By the funded [power and order estimate](funded_wilson_minor_jets.md), $2\mathrm e q t(1+d)^P\le1$ eventually, simultaneously for $q\le6s$. The sum of the absolute values of every coefficient, taking its ordered derivative supremum through order $K$ at the given field, is at most $2^{12s}[(4+m)^2+4]^{3s}$. Derivatives here are of the unmasked polynomials.

For the actual pure Wilson probability law the single-plaquette exponential moment for $\beta(1-\operatorname{tr}U_H/2)/2$ is at most $2^{3/2}$. Each of the $s$ sites lies on at most 24 elementary faces and a site flags when an incident chord exceeds $t$. Thus the probability of any flag in $X$ is at most $24s\,2^{3/2}e^{-\beta t^2/4}$. For each fixed $1\le p<\infty$, the $L^p$ norm of the sum of the coefficient suprema restricted to this event is at most

$$
 2^{12s}[(4+m)^2+4]^{3s}
 (24s\,2^{3/2})^{1/p}
 \exp\!\left[-\frac{\exp(2(\log\log x)^2)}{8p}\right].
$$

Here $s\le(2(\log x)^a+1)^4$. For every $b>0$ the displayed bound is eventually below $x^{-b}$. In fact its ratio to the October forced allowance $\exp[-\exp((\log\log x)^2/5)]$ tends to zero. Conditional expectation against the original positive gauge transitions contracts the $L^p$ norm at every depth. This transports the fine insertions with their fine derivatives already taken. The conditional derivatives of a coarse activity would require differentiating the transition. [Moving bare band](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Shoot/Criteria.lean#L63) · [One-face transfer bound](../wilson/signed_window/temporal_plaquette_transfer.md) · [Gauge pushes on the funded history](selected_history_comparison.md)

**A global bound in the physical signed normalization.** Now let $V$ be the number of fine sites. The thermal signed vacuum partition is $Z_m$, and $Z_{\rm g}$ is the pure Wilson partition on exactly the same lattice. For $m>-1$, the [physical transfer compression, (2)–(4)](wilson_majorana_transfer_compression.md) bounds their ratio from below by the periodic spatial determinant raised to the temporal period. Let $u$ be the sum of the three spatial momentum cosines in that determinant. Its mean over periodic momenta is zero, and $-3\le u\le3$. Concavity bounds $\log(4+m-u)$ from below by its chord between $-3$ and $3$. Averaging that line and retaining the sixth power in the determinant gives

$$
 \frac{Z_m}{Z_{\rm g}}\ge [(4+m)^2-9]^{3V}.
$$

On every fine field the sum of squared moduli of the $2q$-coordinate principal Pfaffians is the squared exterior norm of the $q$th exterior power of the alternating two-form $C D_W(m)$ divided by $q!$ before taking the norm. In a unitary skew normal form its $6V$ blocks have singular amplitudes $\sigma_j$. Expanding the exterior power in that basis gives the elementary symmetric polynomial of order $q$ in the $\sigma_j^2$. The row calculation gives $\sum_{\substack{1\le j\le6V\\\mathrm{skew\ blocks}}}\sigma_j^2=6V[(4+m)^2+4]$. Replacing two nonnegative entries by their mean preserves their sum and increases their product. It consequently increases or preserves each elementary symmetric polynomial, which gives Maclaurin's bound by its value at equal entries. Cauchy–Schwarz over the coordinate sets gives

$$
 \sum_{\substack{I:\, |I|=2q\\\mathrm{coordinate\ sets}}}
 |\operatorname{Pf}((CD_W(m))_I)|
 \le \sqrt{\binom{12V}{2q}\binom{6V}{q}}\,[(4+m)^2+4]^{q/2}.
$$

Take $0\le q\le V$, corresponding to original coordinate source monomials of degree at least $10V$. Insert the weights $5^{-2q}$ and $5^{-q}$ in the two binomial factors. The removed factor $[5^{3/2}\sqrt{(4+m)^2+4}]^q$ is bounded by its $V$th power. Cauchy–Schwarz in $q$ and the two binomial theorems then give the following pointwise estimate for the original source numerator relative to the normalized pure law, divided by the original signed thermal vacuum:

$$
 \frac{Z_{\rm g}}{Z_m}
 \sum_{\substack{I:\,|I|\le2V,\ |I|\text{ even}\\\mathrm{coordinate\ sets}}}
 |\operatorname{Pf}((CD_W(m))_I)|
 \le \left[
 \frac{(6/5)^9\,5^{3/2}\sqrt{(4+m)^2+4}}
 {[(4+m)^2-9]^3}\right]^V
 < (19/25)^V\qquad (|m|\le1/2592).
$$

The last inequality follows by squaring and substituting $4+1/2592$ in the numerator and $4-1/2592$ in the denominator. It holds at every positive bare stiffness. All original Grassmann signs and the unit-modulus charge normalization disappear under the absolute value. Pushing every signed numerator by the same positive October kernels bounds the sum of its absolute densities relative to the pushed pure probability by $(19/25)^V$ at every depth, almost everywhere. Thus the high-source-degree tail is exponentially small even with independent bounded gauge spectators of supremum one for each coefficient. The lower source degrees include the unsaturated physical vacuum. [Exact row, charge, rational inequality and torus checks](check_meadow_patch_pfaffian.py)

The same method reaches source degrees at least $9V$. Write $z=4+m$. On sides at least four the periodic spatial momenta give mean $u^2=3/2$ by discrete Fourier orthogonality. In the absolutely convergent series for $\log(z-u)$, the terms of order at least three have absolute sum at most $u^2/[z^2(z-3)]$, since $|u|\le3$ and each denominator is at least three. After averaging and using $e^{-v}\ge1-v$ the spatial geometric mean is at least

$$
 z-\frac{3}{4z}-\frac{3}{2z(z-3)}.
$$

This increases on $z>3$ and is positive throughout the mass interval. At its lower endpoint $z=4-1/2592$ the displayed expression equals $239289875999/69623445024$. The physical partition ratio is at least the $6V$th power of that number. Now take $q\le3V/2$ and use $3^{-2q}$ and $3^{-q}$ inside the preceding binomial sums. The whole physically normalized absolute sum is bounded by

$$
 \left[
 \frac{(4/3)^9 3^{9/4}[(4+1/2592)^2+4]^{3/4}}
 {(239289875999/69623445024)^6}\right]^V
 <(91/100)^V .
$$

The inequality between bases is rational after taking fourth powers. The same bound holds after each normalized gauge transition relative to its pure marginal. Both estimates also hold in any fixed orthonormal basis of source coordinates because the exterior norms used in the proof are invariant under unitary basis change. [Independent AI review](meadow_patch_pfaffian_review.md)
