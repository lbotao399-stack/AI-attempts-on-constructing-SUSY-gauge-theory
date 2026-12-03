# The spatial Wilson kinetic gap under the absolute Ward marks

Wilson–Majorana B08, [Issue 107][issue], following the November [covariant kinetic stencil][qcd]. On a single periodic time slice write $H$ for the original spatial adjoint Wilson half-Laplacian. Use the positive law proportional to an absolute undivided Ward mark times the Wilson weight. The mark may be the oriented vacuum, a full clover row or a two-history numerator–denominator contrast; its degree in any single link quaternion is at most five. All estimates below on that law allow conditioning on the entire exterior of the spatial slice, including the other history, wherever the conditional normalizer is positive. For every fixed $q>0$, at $\beta=4\log N$ and all sufficiently large periods,
$$
 \mathbb E_{|F|}\|H^{-1}\|_{\rm op}^q \le C_q\beta^q .                     \tag{1}
$$
This is a bound in the original unscaled lattice units. On the [running signed strip][signed], including $m=-12/(25\beta)$ eventually, (1) also holds for the physical signed-vacuum expectation without exterior conditioning. The four-dimensional massive Dirac inverse and the separated signed Ward determinant have different hypotheses.

## A local color matrix in the original representation

At a root site $x$ use either the $k=3$ forward spatial plaquettes or all $k=6$ spacetime plaquettes based there. Their adjoint rotations are $R_i$, with $i$ labeling these planes. Write $L_x$ for the least eigenvalue of $\sum_{i\;\mathrm{planes}}(I-R_i)^*(I-R_i)$ on the three real adjoint colors, with the original invariant Euclidean metric. The private link of the $(\mu,\nu)$ plaquette, $\mu<\nu$, is the $\nu$-link at $x+\hat\mu$. It occurs once in that plaquette and in none of the other selected plaquettes. Uniformly conditional on the exterior of these private links, for $0<u\le1$,
$$
 \Pr_{|F|}\bigl((1+\beta)L_x\le u\mid\mathrm{exterior}\bigr)
 \le C_k u^{k-1}.                                                         \tag{2}
$$
For a selected plaquette write its fundamental quaternion as $(q_i,s_i)$ with scalar half-trace $q_i$ and imaginary three-vector $s_i$. The rotation identity gives $\|(I-R_i)v\|^2=4|s_i\times v|^2$ for every real color vector $v$. On the event in (2) choose $j$ with largest $|s_j|$. Up to a null set its axis $n_j=s_j/|s_j|$ exists. For a unit minimizing vector $v$ choose its sign so that $v\cdot n_j\ge0$. Then $|v-n_j|\le\sqrt2 |s_j\times v|/|s_j|$. For every $i\ne j$ this gives
$$
 \|(I-R_i)n_j\|\le (1+\sqrt2)\sqrt{u/(1+\beta)} .
$$
The [one-link great-circle estimate][image] bounds the image density of a fixed unit color under adjoint link rotation by $C(1+\beta)$ relative to uniform sphere probability, conditional on all other links. Its proof integrates the absolute-polynomial Wilson bound around the Haar fiber. Fixed left or right rotations and reversal of the private link preserve the bound. Freeze the largest plaquette's private link as well, and drop the ordering after taking the preceding necessary conditions. Each remaining cap has sphere probability at most its squared chord radius divided by four. Integrating the private links one at a time costs at most $Cu$ each because every other cap depends on different private links. Summing over $j$ proves (2). In particular $\mathbb E_{|F|} L_x^{-q}\le C_q(1+\beta)^q$ for $q<k-1$. The local threshold is sharp already for the positive-mass vacuum at fixed period: give the first plaquette a noncentral angle, keep the other angles in fixed noncentral intervals, and place their axes within $\sqrt u$ of its axis. The private links parametrize these plaquettes by independent Haar coordinates before weighting, and the positive-mass density is bounded below at fixed cutoff. This event has probability at least $c_N u^{k-1}$ and $L_x\le C u$, giving divergence for $q\ge k-1$.

The same argument gives every fixed moment for the Green block at a root, conditional on only a finite set of links being released. In a spatial plane use the rectangles of height one and widths $1,\ldots,h$, all based at $x$, with $h+1<N$. The far transverse edge of each rectangle is private to it. Applying the largest-axis argument to their holonomies gives exponent $h-1$. A path of length $2j+2$ bounds its squared return error by $(2j+2)$ times the sum of squared edge gradients on the path. Summing the $h$ inequalities therefore bounds the local matrix times $|\psi_x|^2$ by $C h^2\langle\psi,H\psi\rangle$. By the variational formula for the inverse, the diagonal Green block has norm bounded by $C h^2$ divided by the least eigenvalue of this local matrix. For $h>q+1$ its $q$th moment is at most $C_q(1+\beta)^q$ conditional on all links except the $h$ private ones. This bound on Green blocks allows larger exponents than the individual three-plaquette test.

## From sites to the slice

For a color field $\psi$, telescope its four covariant differences around a based plaquette. The squared return error is at most four times the sum of their squared norms. Sum over the positive spatial faces and all roots. A spatial link occurs in four of these faces, while the Wilson quadratic form is one half the sum of squared link differences. Thus
$$
 \sum_{x\;\mathrm{slice\ sites}} L_x|\psi_x|^2
       \le32\,\langle\psi,H\psi\rangle .
$$
The ordinary nearest-neighbor energy of $a_x=|\psi_x|$ is also bounded by twice this quadratic form. For small $s>0$ tile the three-torus by boxes with sides between $\ell$ and $2\ell$, with $\ell$ comparable to $\min(s^{-1/2},N)$. On a box in which at least half the sites have $L_x\ge s$, the Neumann Poincaré inequality for $a$ gives
$$
 \sum_{x\in Q} a_x^2
 \le C\ell^2\sum_{e\subset Q}|\nabla_e a|^2+
       C s^{-1}\sum_{x\in Q} L_x a_x^2 .
$$
Indeed the box variance pays the first term by the product-interval spectral gap, and summing $|\bar a|^2\le2a_x^2+2|a_x-\bar a|^2$ on the good half bounds the squared box mean. If every box has its good half, summing yields $H\ge c s I$.

If a box has a bad half, a fixed-degree greedy packing selects at least $c|Q|$ sites with disjoint plaquette stars and $L_x<s$. Summing over at most $2^{|Q|}$ choices and iterating (2) for the selected stars gives, whenever $C(1+\beta)s\le1/2$,
$$
 \Pr_{|F|}(\lambda_{\min}(H)<c s\mid\mathrm{slice\ exterior})
 \ \le\ C N^3 [C(1+\beta)s]^{c'\min(s^{-3/2},N^3)} .                    \tag{3}
$$
Set $s_0=c_0/(1+\beta)$ with sufficiently small fixed $c_0$. For $s\le s_0$ the exponent in (3) is bounded below by $M=c''(1+\beta)^{3/2}$ for large $N$. Integrating $q s^{-q-1}\Pr(\lambda_{\min}<cs)$ on $(0,s_0)$ costs at most $C_q s_0^{-q}N^3 2^{-M}/(M-q)$. The remainder of the inverse moment costs $C_q s_0^{-q}$. Since $\log N=\beta/4$, this proves (1). For the actual absolute Pfaffian it includes every mass in the cap. On the running signed strip $Z_{\rm abs}/Z_m\le1+Ce^{-c\beta^2}$, so the absolute bound transfers to the signed slice reading. Applying Hölder with a higher moment from (1) also bounds the negative-Pfaffian contribution by $C_q\beta^q e^{-c'\beta^2}$. This improves the bare operator-norm estimate on this strip in the [positive-slice proof][slice]; its fixed-displacement Green functions had a separate bound.

There is also a bound independent of $\beta$ for the $q$th moment of the bare Green block at $x$, conditional on all links outside a box centered there of side comparable to $(1+\beta)^{1/3}$ (include its one-edge plaquette collar). In a spatial box of side $\ell$, the Neumann cosine expansion gives
$$
 |a_x|^2\le C\sum_{e\subset Q}|\nabla_e a|^2+C\ell^{-3}\sum_{y\in Q}a_y^2.
$$
Indeed each normalized cosine eigenfunction has squared supremum at most $C\ell^{-3}$ and the sum of its reciprocal nonzero eigenvalues is at most $C\ell^2\sum_{0<|j|\le C\ell}|j|^{-2}\le C\ell^3$. The good-half estimate at $s=c_0/(1+\beta)$ now bounds the diagonal inverse by $C[1+\ell^{-3}(\ell^2+1+\beta)]\le C$. The bad-box probability is at most $e^{-c\ell^3}$ by the packing proof. Choose more than $2q+1$ of the rectangles at $x$ inside the box. Their conditional $2q$ moment bound and Cauchy–Schwarz bound the bad-box contribution by $C_q(1+\beta)^q e^{-c\ell^3/2}$. This proves the conditional bounded moment.

## Four-dimensional Wilson inverse columns

Let $W=\operatorname{Re}D_0$ be the four-dimensional covariant Wilson half-Laplacian with its thermal seam. For every configuration it dominates the direct sum of the spatial $H$ over all time slices. Replacing $N^3$ by $N^4$ in the prefactor of (3) pays for a union over the slices. Its integrated small-$s$ tail still gives $\mathbb E_{|F|}\|W^{-1}\|_{\rm op}^q\le C_q\beta^q$. For nonnegative valence mass $m$, $\operatorname{Re}D_m=m+W$ and $W^{1/2}D_m^{-1}W^{1/2}$ is a contraction, by applying the real-part inequality to the solution. The spatial diagonal Green bound therefore controls each endpoint of $D_m^{-1}(x,y)$ by the square root of its spatial diagonal Green block. Conditional on all links outside the union of the two spatial boxes with collars, Cauchy–Schwarz and the one-box bound give a $q$th moment at most $C_q$. This includes coincident boxes, all exterior values of positive conditional normalization, and arbitrary bare mass in the polynomial mark.

One also obtains convergence of the **whole inverse column** in the counting $\ell^4$ norm. Use the independently translation-averaged complete absolute contrast of the [action estimate][action] at any mass in its cap. In either history choose a unit spin-color source at $y$. Compare the column in the ordered coordinate tree frame at $y$ to the infinite free massless Wilson column in the same frame, restricted to the centered period cell. The frame can be continued arbitrarily outside the comparison cube, with the antiperiodic seam outside that cube. If $0\le m\le C_0/\beta$, then
$$
 \mathbb E_{|F|}\,\|D_m^{-1}\delta_y-D_{0,\rm free}^{-1}\delta_y\|_4
 \le C_{C_0}\beta^{-1/4}.                                                 \tag{4}
$$
The same bound with constant $C_{b,C_0}$ holds under the full **absolute physical Pfaffian** with sea and valence mass matched for $-b/\beta\le m\le C_0/\beta$, inside the bare cap, for every fixed $0<b<77/100$. It therefore includes the original running mass $-12/(25\beta)$ eventually.

Here are the norm and cutoff estimates. On the four-torus the scalar Sobolev bound on counting norms is $\|a\|_4^2\le C(\|\nabla a\|_2^2+N^{-2}\|a\|_2^2)$. For example, extend periodically over three cells in each coordinate and multiply by a cutoff with edge differences at most $C/N$. On the infinite lattice the discrete $\ell^1$ Sobolev inequality follows by telescoping on coordinate lines and applying the four-coordinate Loomis–Whitney inequality. Applied to $|a|^3$ it gives $\|a\|_4^3\le C\|a\|_4^2\|\nabla a\|_2$ by Cauchy–Schwarz. Apply the torus bound to the length of a spin-color field and use the reverse triangle inequality on every edge. For $m\ge0$, applying this to $u=D_m^{-1}r$ and using $\langle u,Wu\rangle\le|\langle u,r\rangle|\le\|u\|_4\|r\|_{4/3}$ gives
$$
 \|D_m^{-1}\|_{4/3\to4}\le C(1+N^{-2}\|W^{-1}\|_{\rm op}).
$$
This upper bound has bounded second moment. On the angular good set $v=0$ in the [all-period comparison][signed], $\operatorname{Re}D_m\ge\theta_b W+\eta_b/\beta$ for fixed positive constants on the specified running strip. The same derivation gives the deterministic bound $C_b(1+\beta/N^2)$ there.

Set $L=\lfloor\beta^{1/4}\rfloor$. Cut off the free column to radius $L$, identically one through $L/2$, with edge differences at most $C/L$. The [free Wilson column and coordinate tree][column] give column size at most $C(1+j)^{-3}$ at radius $j$. This decay also follows by dyadic Fourier decomposition at the sole pole of the massless Wilson symbol. A frequency annulus of radius $h$ contributes at most $C_s h^3(1+hj)^{-s}$ by summation of Fourier integrals after $s$ integrations by parts. The regular part has arbitrary inverse-power decay. The independently averaged marks are translation invariant in each history. Their action tail (4) in the [absolute pressure estimate][pressure] gives mean action per face at most $C/\beta$ in every orientation, since each face cost is nonnegative. For the physical absolute vacuum the same bound follows by extracting the half-stiffness weight, using $|p|\le e^{CV}$, the signed partition floor and the [pure pressure comparison][action]. Thus the $L^2$ norm of each fundamental plaquette chord in either application is at most $C/\sqrt\beta$. In the ordered tree frame a link at radius $j$ differs from identity by a product of at most $C(1+j)$ conjugated plaquettes, hence its adjoint chord has $L^2$ norm at most $C(1+j)/\sqrt\beta$.

For the truncated column $f_y$, put $r=\delta_y-D_m f_y$. On a dyadic shell of radius $j\le 2L$, the gauge error per site has $L^2$ norm at most $C\beta^{-1/2}(1+j)^{-2}$. Minkowski in $L^{2/(4/3)}$ bounds the $L^2$ norm of its counting $\ell^{4/3}$ norm by $Cj/\sqrt\beta$ on that shell. The mass term has norm at most $C|m|(1+\log L)^{3/4}$ over the whole ball. The free cutoff commutator costs at most $C L^{-1}$, since its pointwise size on the outer shell is at most $C L^{-4}$. Consequently
$$
 \big(\mathbb E\|r\|_{4/3}^2\big)^{1/2}
 \le C[L/\sqrt\beta+|m|(1+\log L)^{3/4}+L^{-1}].
$$
Cauchy–Schwarz with the $4/3\to4$ bound proves (4) for the complete marks at $m\ge0$. The free tail in $\ell^4$ costs at most $C L^{-2}$.

For the physical law at negative mass the same argument gives (4) on $v=0$. On $v>0$ keep the actual Pfaffian weight. Pointwise $|p|\|D_m^{-1}\|_{\rm op}\le H_{c_b/\beta}\beta/c_b$, by omitting the smallest singular pair. The [angular exceptional integral][signed] bounds $\int_{v>0} e^{-\beta E}H_{c_b/\beta}/Z_m$ by $Ce^{-c\beta^2}$. Since $\|u\|_4\le\|u\|_2$, the entire column outside the good set costs at most $C\beta e^{-c\beta^2}$ in absolute vacuum units, including the free column there. The analytic physical zero set is Haar-null. This proves the claimed matched negative-mass result. The counting norm uses original lattice units. The full signed clover ratio at separation $N/3$ still requires a relative bound on its two integrated determinants.

## Curvature on the six measured fields

The [integer field scan][field] takes the imaginary plaquette quaternion to a vector on the grid of step $1/128$. The rounded link product differs from its normalized product by at most $4(4/4096)(1+2/4096)^3$. The imaginary-vector grid adds at most $\sqrt3/256$ in Euclidean norm. Each cross-product matrix is multiplied by two, so the stacked singular values for at most six planes change by less than
$$
 2\sqrt6\,[4(4/4096)(1+2/4096)^3+\sqrt3/256]<1/16 .
$$
The scan tests that the integer sum of the cross-product Grams of the grid numerators exceeds $16j^2 I$ by its three leading principal minors. The squared singular values on the rounded inputs are the eigenvalues of this Gram sum divided by $4096$. At $j=5$ every accepted root therefore has $L_x>1/16$ on the normalized field. With each grid numerator of Euclidean norm at most $130$, every Gram entry including the shift has modulus at most $6(130)^2+1600$, and six cubes of this bound fit a signed 64-bit word. The table gives the lower site fractions in units of $1/10000$, rounded down. The [receipt replay][replay] requires the same field, face, cube and layer records in each independent scan.

| Period | Start (seed) | Three spatial planes | All six planes |
|---:|---:|---:|---:|
| 36 | Cold (209969) | 8601 | 9997 |
| 36 | Hot (210225) | 8621 | 9997 |
| 42 | Cold (411505) | 8498 | 9996 |
| 42 | Hot (412273) | 8525 | 9996 |
| 48 | Cold (213041) | 8413 | 9995 |
| 48 | Hot (213297) | 8439 | 9996 |

## Removing the bad slices in the original signed readings

Let $R$ be the even short scale of the [physical-clock Wronskian estimate][clock], comparable to $\beta^{1/64}$. On its proved mass strip fix a requested rate $D>0$ and a finite number of mass derivatives. Keep only histories in which every spatial slice has
$$
 \lambda_{\min}(H)>\kappa (R\log N/N)^{2/3}
$$
with $\kappa>0$ sufficiently small. The discarded part of each original Ward numerator or denominator, including the prescribed derivatives in true vacuum units, is below $e^{-DN/R}$ even after division by the original positive current Wronskian. In this comparison the Wronskian itself is evaluated at the mass in question.

In (3) the inverse $3/2$ power of the displayed cutoff is $\kappa^{-3/2}N/(R\log N)$, while $\log(1/[C(1+\beta)s])/\log N\to2/3$. Reducing $\kappa$ pays any requested multiple of $N/R$ in the exponent. Take the union over $N$ slices and the two histories. For signed vacuum units the [clipped partition][signed] bounds the integral of the product of singular pairs clipped at $c_b/\beta$ by twice $Z_m$ eventually. At fixed exterior degree $2j$ this product times $(\beta/c_b)^j$ dominates the absolute complementary cofactor for orthonormal marks. The actual source norms, spatial sums and the finite number of additional mass insertions cost at most a polynomial in $N$ at fixed order. Thus the absolute integral of each required mark is at most polynomial in $N$ in true vacuum units. Apply (3) under that mark's own absolute law; its one-link degree stays at most five under mass differentiation. If its absolute integral is zero there is no loss to bound. This also controls removal and renormalization of the signed vacuum by the finite quotient rules. The inverse Wronskian costs at most $C g^{-4}R^{17}e^{64(t-R)/R}$ on the cited strip. All these factors fit into the chosen margin. Combined with the [adjoint action restriction][action], the two physical histories can be restricted simultaneously to that range and to the stated bare spatial edge. No Ward denominator bound is assumed in this excision.

Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer scope_review checked the private-link and loop estimates, derived the box, conditional Green and Wronskian estimates, and independently checked (4), its Sobolev constant and its negative-mass exceptional integral. The constants in (1)–(3) do not establish a numerical lower gap coefficient of $12/25$.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: ../qcd/MASS_BRIDGE.md
[image]: marked_kinetic_lower_tail.md#conditioning-on-the-tree-and-the-original-marked-links
[slice]: physical_spatial_resolvent.md
[signed]: all_period_clipped_normalization.md
[clock]: physical_clock_signed_low_overlap.md
[action]: ward_low_action_excision.md
[column]: growing_clock_gluino_sources.md
[pressure]: absolute_ward_contrast_pressure.md
[field]: measure_ward_temporal_center.py
[replay]: check_ward_temporal_center.py
