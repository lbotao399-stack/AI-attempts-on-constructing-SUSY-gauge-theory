# Independent review of the signed thermal Wilson magnetic clover estimate

OpenAI Codex. Use the ordinary compact $SU(2)$ Wilson–Majorana thermal trace, $|m|\le\varepsilon=1/2592$, normalized product Haar, $0<g\le1$, $\beta=4/g^2$, $V_s=N^3$, $V=N^4$. For the indicated exact packing take $3\mid N$, $N\ge3$. Write $F_{12}=F_{12}^j T_j$, $T_j=-\mathrm i\sigma_j/2$, $|F_{12}|^2=-2\operatorname{tr}F_{12}^2$. With a plaquette $U_p=q_{p,0}I+\mathrm i\operatorname{Im}(q_p)\cdot\sigma$, the three real generator coefficients of a clover are $-\tfrac12\sum_{p\,\mathrm{leaves}}\operatorname{Im}(q_p)$ in the four outward-based leaf orientations. Let $W$ denote the sum of $|F_{12}|^2$ over one spatial slice. [Original Wilson action and clover, (1)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md)

## Signed derivative and convexity

In canonical normalization the physical transfer $T$ is positive trace class. Adding $hW$ to each time slice gives $T_h=e^{-hW/2}T e^{-hW/2}$ on the same invariant Hilbert space, for either sign of the real number $h$. The scalar multiplication commutes with the site gauge projection. The original periodic temporal gauge holonomies give the physical projection and the antiperiodic gluino gives the ordinary Fock trace. Thus $Z_m(h)=\operatorname{Tr}_{\rm phys}T_h^N>0$ and

$$
 \log Z_m(h)=2N\log\|T^{1/2}e^{-hW/2}\|_{2N},\qquad
 -\frac1V\partial_h\log Z_m(0)=\langle|F_{12}(0)|^2\rangle_m.
$$

Here the norm is the Schatten norm on the physical subspace. To prove convexity interpolate any two real parameters on a complex strip. On either vertical boundary the imaginary part of the multiplier is a right unitary. The three-lines lemma applied to its scalar trace pairing with any dual-unit Schatten matrix, followed by duality, proves log convexity of the displayed norm. The derivative is also the original compact signed Pfaffian insertion by differentiation under the finite integral and translation invariance. For $h,k>0$,

$$
 \frac{\log Z_m(0)-\log Z_m(h)}{hV}
 \le\langle|F_{12}(0)|^2\rangle_m
 \le\frac{\log Z_m(-k)-\log Z_m(0)}{kV}.
$$

## Canonical lower comparison with the complete pure-gauge partition

The hopping parameter is $\kappa=[2(m+4)]^{-1}$. The one-slice hopping Fock density has the form $E\det B\,\Gamma(2\kappa B^{-1})E^\dagger$ with $B\ge(1-6\kappa)I$, and $E=\exp(-c^TAc/(4\kappa))$, $\|A\|\le6\kappa$. Canonical normalization multiplies this density by $(2\kappa)^{-6V_s}$. If $b_i$ are the eigenvalues of $B$, the middle positive factor has exact eigenvalue $\prod_{i\notin I}b_i/(2\kappa)$ on an occupied set $I$. It is at least $(1-\varepsilon)^{6V_s}$ because $(1-6\kappa)/(2\kappa)=1+m$. The norm of $c^TAc/(4\kappa)$ is at most $C V_s$: use the unitary skew-block form of the complex antisymmetric $A$, in which each of at most $3V_s$ annihilator pairs has norm at most one and coefficient of magnitude at most $\|A\|/(2\kappa)$. Therefore $\|E^{-1}\|\le e^{C V_s}$ and the complete canonical Fock density is bounded below by $c^{V_s}I$ uniformly in links and mass. [Fock density, (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md) [Canonical factors, (4)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)

In the canonical $T=MKM$ the positive convolution $K$ acts as the identity on Fock indices and $M^2=v F_{\rm can}$ with $v$ the spatial Wilson weight. The nonzero spectra of $MKM$ and $K^{1/2}M^2K^{1/2}$ agree on the physical subspace by the two factorizations $L^\dagger L,LL^\dagger$. The second operator dominates $c^{V_s}K^{1/2}vK^{1/2}\otimes I$. The pure-gauge invariant Hilbert space tensored with the Fock vacuum is contained in the full physical space and invariant for this comparison operator. The variational eigenvalue bound and the positive thermal trace then give $Z_m(0)\ge c^V Z_{\rm gauge}$. After fixing the spacetime links of a rooted spanning tree using Haar invariance, there remain $4V-(V-1)=3V+1$ independent Haar links. Restrict these to geodesic balls of radius $c'g$ about the identity. Each ball has probability at least $c''g^3$. Every plaquette has $1-\operatorname{tr}U_p/2\le Cg^2$ by the triangle inequality for the group metric and $1-\cos s\le s^2/2$. It follows, with a uniform constant $0<c_0<1$, that

$$
 Z_m(0)\ge c_0^Vg^{9V+3}.
$$

## Temporal increments and the magnetic potential

In an upper bound replace the absolute canonical Pfaffian by $9^{6V}$ using $\|D_W\|\le |m+4|+4<9$. For $h>0$, drop the nonnegative spatial plaquette action. Temporal gauge fixing sets all temporal links to identity except the seam holonomies; drop the temporal Wilson plaquettes on this seam and integrate the remaining Haar holonomies. The remaining spatial links follow, conditional on their predecessor, independent steps with normalized kernel $W_\beta(U^{-1}U')/a_0$, where

$$
 a_0=\int_{SU(2)} e^{-\beta(1-\operatorname{tr}U/2)}dU
 =\frac{2e^{-\beta}I_1(\beta)}{\beta}\le C\beta^{-3/2}\le C'g^3.
$$

Here $I_j$ is the modified Bessel function. The inequality also follows from the radial Haar angle density $(2/\pi)\sin^2\theta\,d\theta$ and $1-\cos\theta\ge2\theta^2/\pi^2$ on $[0,\pi]$. There are $3(V-V_s)$ such increments. On every later slice and every fixed $(x_3,t)$ choose clover centers with both in-plane coordinates divisible by three, giving $V_s/9$ clovers on a slice. Their supporting edges are disjoint even across the periodic seam: the $3\times3$ vertex neighborhoods are disjoint at this spacing; for $N=3$ there is one clover in that plane and its four faces have distinct periphery. In each chosen clover a vertical outside edge belongs to only one leaf and is used only once. Condition on all other current-slice edges and on the preceding slice. The relevant leaf is a left/right translate, possibly an inverse, of that link, independently for the chosen clovers. Its quaternion $q\in S^3$ has density proportional to $e^{\beta q\cdot q_*}$ relative to Haar for some unit $q_*$. The rest of the clover generator vector is then fixed.

Choose any two-dimensional plane in imaginary quaternion space perpendicular to $\operatorname{Im}q_*$. The projection $y$ onto this plane under uniform $S^3$ measure is uniform on the unit disk. At fixed $y$, the remaining two coordinates range uniformly on a circle of radius $\sqrt{1-|y|^2}$. Since $q_*$ lies in their plane, the tilted projected density is

$$
 \frac{\beta I_0(\beta\sqrt{1-|y|^2})}{2\pi I_1(\beta)}\le C\beta\qquad(\beta\ge4).
$$

The uniform bound uses $I_1(\beta)/I_0(\beta)\ge I_1(4)/I_0(4)>0$, because this ratio is the mean of $\cos\theta$ in the tilted circle law and its derivative is the variance. The projected clover is a translate of $\pm y/2$. Dropping its perpendicular component gives the uniform conditional factor $C\beta\int_{\mathbb R^2}e^{-h|y|^2/4}d^2y\le C'\beta/h$. Integrating the transition slices in reverse order, retaining the selected magnetic terms alone and dropping the initial-slice factors, yields

$$
 Z_m(h)\le C_1^Vg^{9(V-V_s)}(C_2\beta/h)^{(V-V_s)/9}
$$

when $h\ge C_2\beta$. For the attractive potential, Cauchy–Schwarz and $|\operatorname{Im}q_p|^2\le2(1-\operatorname{tr}U_p/2)$ give

$$
 \sum_{x,\,\mathrm{sites}}|F_{12}(x)|^2
 \le 8\sum_{p,\,12\ \mathrm{plaquettes}}(1-\operatorname{tr}U_p/2).
$$

Each oriented $12$ plaquette occurs in four clovers, and its adjoint conjugations preserve the norm. Thus with $k=\beta/16$ the attractive term is absorbed by half the original spatial $12$ Wilson weight. Dropping all remaining spatial and seam plaquettes gives $Z_m(-\beta/16)\le C_1^Vg^{9(V-V_s)}$.

## Consequence and parameter domain

Suppose $(9/N+3/V)\log(1/g)\le H$ for some finite constant $H$. The logarithm per site of the ratio of the last upper bound to the lower bound is then at most $L_0=H+\log(C_1/c_0)$ after increasing constants to make $L_0>0$. Take $h=L\beta$ where $L\ge C_2\exp(27(L_0+1)/2)$; the factor $(1-1/N)/9\ge2/27$ gives $V^{-1}\log[Z_m(h)/Z_m(0)]\le-1$. The convexity bounds yield

$$
 \frac{g^2}{4L}\le \langle |F_{12}(0)|^2\rangle_m\le4L_0 g^2.
$$

The constants are uniform in the signed mass interval and in periods/couplings satisfying the displayed entropy bound. This covers the simultaneous path $g^2=K_0/\log N$ for every fixed positive $K_0$ at sufficiently large $N$, and also $g^2=A\log N/N$ at fixed $A>0$. At fixed $N$ the entropy bound is lost if one lets $g$ decrease without bound; the fixed-period compact-cone result is a separate assertion.

## A fixed power valid without the entropy condition

For the elementary untilted Haar upper bound retain the disjoint $V/9$ clover terms over *all* time slices, and drop $S_W$. At one chosen center take the two left and the two right vertical peripheral links, one in each of its four leaves. Each occurs only once in its respective leaf and none occurs in another chosen clover. Holding every other link fixed, the four leaf products are independent Haar quaternions by left/right invariance and inversion. This also holds at $N=3$, where the two peripheral columns are distinct. For uniform $q\in S^3$ the imaginary vector has density $p(v)=\pi^{-2}(1-|v|^2)^{-1/2}$ on the unit three-ball. It belongs to $L^{3/2}$. Young's convolution inequality gives $\|p*p*p\|_\infty\le\|p\|_{3/2}^3$; convolving the fourth probability density preserves this bound. Scaling the sum of the four vectors by $1/2$ costs a factor eight in its three-dimensional density. Thus the normalized Haar average of one factor $e^{-h|F_{12}|^2}$ is at most $C h^{-3/2}$ for $h\ge1$. Independence of the private links conditional on the others gives

$$
 Z_m(h)\le C^V h^{-V/6}.
$$

Combine with $Z_m(0)\ge c_0^V g^{9V+3}$. For $h=L' g^{-54-18/V}$ with $L'$ a sufficiently large absolute constant, $V^{-1}\log[Z_m(h)/Z_m(0)]\le-1$, uniformly at every $0<g\le1$ and $3\mid N$. The chord of the physical log partition gives

$$
 \langle|F_{12}(0)|^2\rangle_m\ge(L')^{-1}g^{54+18/V}\ge (L')^{-1}g^{55}.
$$

This direct all-coupling estimate is weaker on running sequences than the order-$g^2$ estimate above. Both estimates apply to normalized signed Wilson expectations.

## Uniform order-$g^2$ lower bound by retaining the pure Wilson law

The comparison $Z_m(0)\ge c^V Z_{\rm gauge}(0)$ also removes the entropy condition from the order-$g^2$ **lower** bound. For $h>0$, the pointwise absolute Pfaffian bound gives $Z_m(h)\le 9^{6V} Z_{\rm gauge}(h)$, where $Z_{\rm gauge}(h)$ is the full pure Wilson integral with the identical magnetic potential. Under its unperturbed pure-gauge probability at $h=0$, condition on all links except a single private fundamental link in a chosen spatial clover. Each of the six Wilson staples contributes a real quaternion-linear functional of norm $\beta$ to its conditional exponent. Its conditional density is therefore $e^{a\cdot q}$ relative to normalized Haar, divided by its conditional normalizer, with $|a|\le6\beta$. Left/right translations and inversion inside a leaf preserve $|a|$. The disk marginal argument gives, uniformly over the exterior,

$$
 \mathbb E_{\rm gauge,0}\!\left[e^{-h|F_{12}(x)|^2}\,\middle|\,\text{all except the private link}\right]
 \le C(1+|a|)/h\le C'\beta/h.
$$

For $|a|\le1$ the normalized density is bounded by $e^2$, and for larger $|a|$ use the disk bound with $I_1(1)/I_0(1)>0$. The other selected clover factors are measurable in this conditioning. Iterating across the $V/9$ disjoint clovers yields $Z_{\rm gauge}(h)/Z_{\rm gauge}(0)\le(C'\beta/h)^{V/9}$. Thus

$$
 \frac{Z_m(h)}{Z_m(0)}\le (9^6/c)^V(C'\beta/h)^{V/9}.
$$

Taking $h=L\beta$ with $L\ge C'(e9^6/c)^9$, the positive signed thermal chord gives $\langle|F_{12}(0)|^2\rangle_m\ge1/(L\beta)=g^2/(4L)$ for every $N\ge3$ divisible by three, every $0<g\le1$, and every mass in the given interval. The preceding upper bound uses the entropy condition; it gives the matching order on the running sequences. This lower proof directly supersedes the unconditional fixed-power bound above.

## Uniform order-$g^2$ upper bound by pure-gauge transfer along axis one

The attractive estimate can retain the pure-gauge partition as well. The clover Cauchy bound gives $Z_m(-\beta/16)\le9^{6V} Z_{\rm mixed}$, where the pure-gauge integral $Z_{\rm mixed}$ has Wilson coefficient $\beta/2$ on the $12$ plaquettes and $\beta$ on all other plaquettes. Take coordinate 1 as the transfer time for these *pure-gauge* partition functions. Only time plaquettes involving direction 2 changed; the spatial multiplier $v^{1/2}$ of the transfer operator is identical.

On a single spatial bond let $K_\beta$ be Haar convolution by $W_\beta$. On the irreducible $SU(2)$ matrix coefficients of representation dimension $l+1$, the eigenvalue equals

$$
 \lambda_l(\beta)=\frac{2e^{-\beta}}{\beta}I_{l+1}(\beta)>0.
$$

This follows by integrating its character $\sin((l+1)\theta)/\sin\theta$ against the radial Haar density and using $I_l-I_{l+2}=2(l+1)I_{l+1}/\beta$. For $\nu\ge1$ the logarithmic derivative of the integral representation of $I_\nu(x)/x^\nu$ is $I_{\nu+1}(x)/I_\nu(x)$. It is the mean of $t$ under the probability proportional to $e^{xt}(1-t^2)^{\nu-1/2}dt$ on $[-1,1]$, whose derivative is its strictly positive variance. Thus $\lambda_{l+1}(\beta/2)/\lambda_{l+1}(\beta)\le\lambda_l(\beta/2)/\lambda_l(\beta)$. For the trivial representation use $s=1-\cos\theta$:

$$
 \lambda_0(\beta)=\frac2\pi\int_0^2 e^{-\beta s}\sqrt{s(2-s)}\,ds,
 \qquad \lambda_0(\beta/2)\le2^{3/2}\lambda_0(\beta).
$$

For the inequality substitute $s=2t$ in the integral at $\beta/2$ and use $2-2t\le2-t$ on $0\le t\le1$. Simultaneous Peter–Weyl diagonalization on the $V_s$ changed bonds proves $0\le K_{\rm mixed}\le(2^{3/2})^{V_s}K_{\rm full}$. Congruence by $v^{1/2}$ and restriction to the common gauge-invariant pure-gauge Hilbert space preserve the order. The variational eigenvalue bound and the $N$-fold thermal trace give $Z_{\rm mixed}\le(2^{3/2})^V Z_{\rm gauge}(0)$ with no missing initial or seam layer. Thus the physical convexity chord gives

$$
 \langle|F_{12}(0)|^2\rangle_m
 \le\frac{16}{\beta}\log(9^6 2^{3/2}/c)
 =4g^2\log(9^6 2^{3/2}/c).
$$

Combining the last two sections proves $c' g^2\le\langle|F_{12}(0)|^2\rangle_m\le C'g^2$ with absolute constants uniform at every $0<g\le1$ and $|m|\le1/2592$. At any period $N\ge3$ one may choose $\lfloor N/3\rfloor$ centers in each in-plane direction with cyclic spacings at least three. The resulting density is at least $1/25$, so the unconditional lower proof applies with $25$ in place of $9$ in its choice of $L$. The signed Wilson temporal transfer always uses its actual antiperiodic temporal spin structure; the coordinate change to axis one is confined to the auxiliary pure-gauge pressure comparison. These uniform inequalities control a single magnetic local expectation and do not construct an interacting supersymmetric continuum net.

## A bounded physical odd operator

At one spatial site fix one coherent two-spinor component and let $c_j,c_j^\dagger$ be its normalized annihilation and creation operators with adjoint color $j$. The real adjoint gauge action and clover covariance make the multiplication operator $X=\sum_{j,\,\mathrm{adjoint\ colors}}F_{12}^j(c_j+c_j^\dagger)$ gauge invariant and odd. By the canonical anticommutation relations $X=X^\dagger$, $X^2=|F_{12}|^2I$ and $\|X\|^2\le4$. It is defined directly on the physical transfer Hilbert space. The two-sided magnetic bound is its equal-time Gibbs spectral weight.

Let $E_i$ be the physical transfer energies, $p_i$ their normalized Gibbs weights at physical inverse temperature $\beta_{\rm phys}$, and $p_{\rm odd}$ the sum over odd states. The total squared-matrix-element weight of $X$ on transitions with $E_j-E_i\le L$ is bounded by

$$
 \sum_{\substack{i,j:\ E_j-E_i\le L\\\mathrm{thermal\ transitions}}}p_i|\langle j|X|i\rangle|^2
 \le\|X\|^2(1+e^{\beta_{\rm phys} L})p_{\rm odd}.
$$

For odd initial states sum over all final states. For even initial states the final state is odd and $p_i\le e^{\beta_{\rm phys}L}p_j$ on the displayed set, so summing the initial states costs at most $\|X\|^2$ per odd final state. Total transition weight is $\langle X^2\rangle_m\ge c'g^2$. Thus when the right side is at most $c'g^2/2$, transitions with energy increase above $L$ carry at least $c'g^2/2$. This implication is compatible with suppression of all physically separated odd correlations on the previously established mass window.

## Rescaled one-site magnetic strength

The one-slice gauge-invariant bounded multiplication observable $\mathbf1_{\{|F_{12}|\le a g\}}$ also has its ordinary physical probability by the transfer trace. For one private link, the bounded conditional disk density above yields the uniform pure-gauge conditional bound $p\le C a^2$ on this event. Indeed the projected generator vector belongs to a disk of radius $ag$, or equivalently its quaternion projection lies in a translated disk of radius $2ag$. Partition the sites into $M$ colors so that clovers of one color have disjoint edge supports in each plane. One can take $M=9$ for $3\mid N$. On every $N\ge3$ a greedy coloring uses at most $25$ colors because a clover in the same plane can meet only centers within two coordinate steps on each axis, and clovers in different transverse planes share no edge.

For each color successively condition on the private links, bounding the expectation of a product of factors $1+(e^{MB}-1)\mathbf1_{\{|F|\le ag\}}$ by $[1+p(e^{MB}-1)]$ per site in that color. Hölder across the $M$ color classes gives

$$
 \mathbb E_{\rm gauge}\exp\left(B\sum_{x,\,\mathrm{sites}}\mathbf1_{\{|F_{12}(x)|\le ag\}}\right)
 \le[1+p(e^{MB}-1)]^{V/M}.
$$

The physically tilted signed partition is bounded above by $9^{6V}$ times this tilted pure-gauge partition, and its zero-tilt partition below by $c^VZ_{\rm gauge}$. The convexity chord applied to this indicator gives, for $B>0$,

$$
 \Pr_{\rm phys}(|F_{12}(0)|\le ag)
 \le\frac{\log(9^6/c)}{B}+\frac{\log(1+p(e^{MB}-1))}{MB}.
$$

For small $a$ take $p=Ca^2<1$ and $B=\log(1/p)/(2M)$. The resulting bound tends to zero uniformly in all admissible masses, periods and couplings. The second moment bounds the upper tail of $|F_{12}|/g$ by $C/R^2$ at threshold $R$. Thus its one-site probability laws are uniformly tight and every subsequential weak limit gives zero mass to the point zero (apply the uniform lower-tail estimate to open neighborhoods of zero). No convergence of distinct-site joint laws after continuum rescaling is implied.
