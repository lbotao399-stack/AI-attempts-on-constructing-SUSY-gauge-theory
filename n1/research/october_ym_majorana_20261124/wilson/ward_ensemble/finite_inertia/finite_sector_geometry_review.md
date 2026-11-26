# Finite Wilson–Majorana sign sectors on the thermal $6^4$ torus

Independent AI geometry review by OpenAI Codex, for Li Botao.

At Wilson inverse coupling $\beta=8$, the two archived fields give the following enclosures. The center of each link box is the unit quaternion obtained by normalizing the archived integer tuple. The column $n_-$ counts the negative eigenvalues of the 7776-dimensional Hermitian even-site Schur matrix. All link chords have radius $r=2^{-20}$ and the mass has half-width $w=2^{-16}$.

| Seed | Center mass $m$ | $n_-$ | Center Schur gap lower bound | Schur gap lower bound in the box | Lower bound for $\operatorname{Re} D_W(0)$ in the box | Wilson plaquette price upper bound in the box |
|---|---:|---:|---:|---:|---:|---:|
| 810019 | $-3/4$ | 3890 | $253318441/2^{40}$ | $77157417/2^{40}$ | $23073155/2^{30}$ | $6451528407/2^{23}<770$ |
| 810011 | $-7/8$ | 3886 | $62648813/2^{38}$ | $19657133/2^{38}$ | $10533473/2^{29}$ | $13029974423/2^{24}<777$ |

**Integer curvature bound.** For a based plaquette with integer quaternion product $(w_0,v)$, its normalized adjoint rotation $R$ satisfies

$$
(I-R)^T(I-R)=2I-R-R^T=4\frac{|v|^2I-vv^T}{w_0^2+|v|^2}.
$$

The norm and transpose use the Euclidean metric of the three real adjoint coordinates. At each site there are $\binom42\,2^2=24$ plaquettes based at that corner, with the four sign choices in each plane. Telescoping the four unitary transports around one plaquette, then applying Cauchy–Schwarz, bounds its squared difference by four times the sum of its four squared bond differences. An unoriented bond belongs to six plaquettes, counted at four corners each. The sum of squared bond differences is twice the Wilson form $\langle x,\operatorname{Re}D_W(0)x\rangle$ for a spin-color field $x$, with the thermal seam included. Thus the sum of all based-plaquette squared differences is bounded by $4\cdot6\cdot4\cdot2=192$ times this Wilson form. The seam signs multiply to $+1$ around each plaquette.

On the $2^{-24}$ entry grid, flooring a symmetric three-by-three Gram matrix has operator-norm error below three grid units by the maximum absolute row sum. Subtracting three units times the identity gives a matrix lower bound. The three integer leading principal minors in `curvature_bound.py` prove that the sum at every site strictly exceeds the scalar curvature bound. Dividing the respective curvature bounds $69244041/2^{24}$ and $31612707/2^{23}$ by 192 gives the center accretivities $23081347/2^{30}$ and $10537569/2^{29}$. For the Wilson action price $1-w_0/\sqrt{w_0^2+|v|^2}$, the code rounds the square root upward for $w_0\ge0$, downward for $w_0<0$, then floors the scalar quotient on the same grid. This gives the center price upper bounds $6451279575/2^{23}$ and $13029476759/2^{24}$.

**Stability and spectral flow.** A unit quaternion conjugates imaginary quaternions by two unit-norm factors. A chord of length $r$ therefore changes its adjoint rotation in norm by at most $2r$. In each direction the forward and backward transports multiply complementary orthogonal Wilson spin projectors. The sum of the two terms in that direction has norm at most one and changes by at most $2r$. Summing over four directions gives $\|H_{eo}\|,\|H_{oe}\|\le4$ and $\|\Delta H_{eo}\|,\|\Delta H_{oe}\|\le8r$ for the parity-changing hopping blocks. Telescoping the product using one old and one new block yields

$$
\|\Delta(H_{eo}H_{oe})\|\le 4(8r)+(8r)4=64r.
$$

The mass diagonal $(4+m)^2$ changes by at most $(2(4+m)+w)w$. Subtracting these variations from the center gaps gives the table. The two gaps exceed $2^{-14}$ by $10048553/2^{40}$ and $2879917/2^{38}$. The full massless operator changes by at most $8r$ and both displayed accretivities exceed $1/64$. Each fundamental plaquette price changes by at most $4r$ by telescoping four unit quaternion factors. There are $6\cdot6^4=7776$ positive plaquettes.

On each field box $D_W(m')$ has strictly positive real part for every $m'\ge-1/64$. Its heavy-mass continuation has even Schur inertia 3888. For increasing mass the net upward Kramers-pair count equals half the fall in negative inertia. The two open mass intervals and their signed counts are

$$
\left(-\frac{49151}{65536},-\frac{1}{64}\right):\ \frac{3890-3888}{2}=1,
\qquad
\left(-\frac{57343}{65536},-\frac{1}{64}\right):\ \frac{3886-3888}{2}=-1.
$$

These multiplicity counts allow repeated zeros and zero net contributions at tangencies. Throughout each certified mass box the charge-normalized Pfaffian sign is $(-1)^{(n_--3888)/2}=-1$.

**Sector probability.** Fix tree gauge with the value of the gauge transformation set to the identity at one root. Conditional on the tree links, independent non-tree Haar links are multiplied on the left and right by fixed group elements. There remain $4\cdot6^4-(6^4-1)=3889$ independent unit quaternions. The normalized Haar measure $p(r)$ of one chord ball is

$$
\theta=2\arcsin(r/2),\qquad
p(r)=\frac{2}{\pi}\int_0^{\theta}\sin^2t\,dt
=\frac{\theta-\sin(2\theta)/2}{\pi}.
$$

The rooted coordinate ball has product Haar probability $p(r)^{3889}$ and its full gauge saturation has at least this probability. The four independent central boundary twists can be implemented by changing the signs of all fundamental links crossing a chosen periodic cut in each selected direction. Each plaquette contains an even number of cut crossings. Thus the Wilson weight and adjoint matrix stay identical. After restoring rooted tree gauge, two twists differ on at least one non-tree chord because their central holonomies differ on a fundamental torus cycle. On that chord their centers have Euclidean distance 2. The $2^4$ rooted balls are disjoint for $r<1$.

For masses in either interval $|m'-m|\le2^{-16}$, the squared norm of every physical Wilson row is $(4+m')^2+4$. The eight neighbours are distinct, and in each axis the adjoint links are orthogonal and its two orthogonal spin projectors sum to $I$. Hadamard's determinant bound gives

$$
\left|\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf} C}\right|
\le\big((4+m')^2+4\big)^{3888}<16^{3888}.
$$

The two respective upper bounds for the squared row norm are $62545887233/2^{32}$ and $59123318785/2^{32}$. On the negative box $|\det D_W|=|\det H|$ for the even Schur matrix $H$, so the same absolute Pfaffian exceeds $(2^{-14})^{3888}$. With normalized Haar prior and Wilson weight $e^{-8S}$ for plaquette price $S$, the probability in the measure weighted by the absolute Pfaffian satisfies

$$
\Pr(-)\ \ge\ 16\,p(2^{-20})^{3889}e^{-8S_{\max}}2^{-18\cdot3888},
\qquad S_{\max}=770\ \text{or}\ 777
$$

in the respective mass intervals.

At the identity field and thermal temporal momenta $p_0=(2k+1)\pi/6$ with integer $k$, the free squared singular value equals $(m'+\sum_{\mu\in\mathrm{axes}}(1-\cos p_\mu))^2+\sum_{\mu\in\mathrm{axes}}\sin^2p_\mu$. Put $u_\mu=1-\cos p_\mu$. Expansion gives $m'^2+2(1+m')\sum_{\mu\in\mathrm{axes}}u_\mu+2\sum_{\mu<\nu\,\in\,\mathrm{axes}}u_\mu u_\nu$. Since $1+m'>0$, its minimum is attained at zero spatial momenta and $\cos p_0=\sqrt3/2$. In the two windows $0<1+m'\le17/64$. Hence

$$
\sigma_{\min}(D_W)^2=1+(1+m')^2-\sqrt3(1+m')
>1+(17/64)^2-(7/4)(17/64)=2481/4096>9/16.
$$

In the identity chord box of radius $1/16$ the minimum singular value exceeds $3/4-8/16=1/4$. The Pfaffian is positive by radial continuation to identity and the free continuation to heavy mass, since $|\sin p_0|\ge1/2$ at all momenta. The plaquette price is half its squared chord from identity, at most $(4/16)^2/2=1/32$, giving $S\le243$. The full Dirac dimension is $12\cdot6^4=15552$, so

$$
\Pr(+)\ \ge\ 16\,p(1/16)^{3889}e^{-1944}4^{-7776}16^{-3888}.
$$

**Small singular values under the original Wilson measure.** In either mass window a lower tail and divergent inverse moments follow directly from the two open sign sectors. In rooted tree coordinates let $T_t$ multiply each non-tree link on the left by the shortest quaternion geodesic from identity to that link of the negative center, at parameter $0\le t\le1$. Each coordinate has speed at most $\pi$. Every $T_t$ preserves product Haar measure. The $16$ disjoint central twists of the rooted identity ball of radius $2^{-20}$ start in the positive sector and end under $T_1$ in the negative sector since central signs commute with the interpolation. Each path from these balls therefore contains a time $t_*$ for which the least singular value $\sigma_{\min}(D_W)$ is zero. Along the path,

$$
\sigma_{\min}(D_W(T_tU))\le\|D_W(T_tU)-D_W(T_{t_*}U)\|\le8\pi|t-t_*|.
$$

For $0<\varepsilon\le8\pi$, at least $\varepsilon/(8\pi)$ of the unit time interval satisfies $\sigma_{\min}<\varepsilon$. Integrating the indicator in $U,t$ and using Haar invariance at each fixed $t$ gives

$$
\Pr_{\rm Haar}\{\sigma_{\min}<\varepsilon\}\ge16p(2^{-20})^{3889}\frac{\varepsilon}{8\pi}.
$$

For the normalized pure Wilson probability, multiply the right side by $e^{-8\cdot15552}$ since $0\le S\le2\cdot7776$ and the pure Wilson partition function is at most one. The tail integral of $s\varepsilon^{-s-1}\Pr\{\sigma_{\min}<\varepsilon\}$ at the origin diverges for every $s\ge1$. Likewise the charge-normalized Pfaffian $P=\operatorname{Pf}(CD_W)/\operatorname{Pf}C$ is smooth on the compact product of unit quaternions. Along all paths above it is uniformly Lipschitz. For each starting field in either sign-changing construction, $|P(T_tU)|$ is bounded above by a finite constant times $|t-t_*|$. Tonelli's theorem and fixed-time Haar invariance therefore give

$$
\mathbb E_{\rm Wilson}[\sigma_{\min}^{-s}]=\mathbb E_{\rm Wilson}[|P|^{-s}]=\infty\quad(s\ge1),
\qquad
\mathbb E_{|P|\,\rm Wilson}[|P|^{-s}]=\infty\quad(s\ge2).
$$

For the second expectation the integrand against the original Wilson measure is $|P|^{1-s}$. The zero set of $P$ is Haar null because $P$ is real analytic on the connected product and is nonzero at identity. The estimates apply at each fixed mass in the indicated intervals.

**A simple Pfaffian zero and the absolute-measure inverse second moment.** Apply the negative-center translations one non-tree link at a time. Almost every starting field in the positive identity ball has nonzero $P$ at every segment endpoint. Indeed, there are finitely many endpoints and each endpoint map preserves Haar measure. Since the first and last signs differ, some fixed link segment changes the sign on a positive-Haar-measure set of starting fields.

Extend that single-link rotation to its complete adjoint circle. Write $z=e^{i\phi}$ for its complex phase. The adjoint rotation about its fixed axis has weights $1,z,z^{-1}$ on three complex lines. A fixed left or right adjoint factor preserves the rank of each coefficient. The full Dirac matrix on this circle has the form

$$
D_W=A_0+zA_1+z^{-1}A_{-1},\qquad
\operatorname{rank}A_1,\operatorname{rank}A_{-1}\le 2+2=4.
$$

For each nonconstant power, one forward and one backward hop vary, each with a rank-one color coefficient and rank-two spin projector. By column multilinearity, a nonzero term in $\det D_W$ can choose at most four columns from either nonconstant coefficient. Thus its Laurent exponents lie in $[-4,4]$. The Pfaffian $P$ is a Laurent polynomial by its matching expansion. Its square equals $\det D_W$, so its extreme exponents lie in $[-2,2]$ and $z^2P(z)$ is a polynomial of degree at most four. It is nonzero at the two opposite-sign endpoints. On the full circle a real periodic function with both signs has at least two distinct zeros of odd multiplicity. If each had multiplicity at least three, $z^2P(z)$ would have at least six zeros counted with multiplicity. Therefore at least one zero is simple.

At that zero $\phi_*$ the derivative of $P$ along the real link circle is nonzero. The implicit function theorem gives a smooth real hypersurface in field space at this point. The skew form $CD_W$ has precisely two complex null directions there. Indeed if its corank were at least four, every Pfaffian minor obtained by deleting two rows and their columns would vanish, and hence every directional derivative of its Pfaffian would vanish. Charge symmetry identifies the two null directions as one Kramers pair.

In a sufficiently small one-dimensional neighborhood of $\phi_*$ one has $|P|\ge c|\phi-\phi_*|$ for some $c>0$. The least singular value satisfies $\sigma_{\min}\le |\phi-\phi_*|$ since varying one adjoint axis rotation has norm change at most the angle change and the forward/backward spin projectors are complementary. For each starting field in the indicated positive-measure set, the integral of $|P|\sigma_{\min}^{-s}$ over the whole circle therefore diverges when $s\ge2$. All fixed-angle translations preserve field Haar measure. Applying Tonelli and the strictly positive Wilson weight gives

$$
\mathbb E_{|P|\,\rm Wilson}\big[\sigma_{\min}(D_W)^{-s}\big]=\infty,\qquad s\ge2.
$$

The first inverse moment is finite. The Hermitian operator $\gamma_5D_W$ has doubly degenerate eigenvalues by its antiunitary charge symmetry of square $-I$. Its absolute eigenvalues are the singular values of $D_W$. The absolute Pfaffian is the product of the 7776 singular values, taking one member from each pair. Removing one least singular value leaves $|P|\sigma_{\min}^{-1}\le\|D_W\|^{7775}$, bounded on the compact field space.

For the twelve unit spin-color columns injected by $J_x$ at a fine site $x$, the square of the Frobenius norm is the sum of the twelve squared solution norms. At invertible fields the complete set of these columns gives

$$
\sum_{x\in\mathrm{sites}}\|D_W^{-1}J_x\|_F^2
=\|D_W^{-1}\|_F^2\ge\sigma_{\min}^{-2}.
$$

Translations preserve the Wilson and absolute-Pfaffian law. Translating through the fixed temporal seam permutes sites and multiplies the spinors crossing the seam by $-1$, a unitary conjugation preserving all column norms. Each summand has the same expectation, so $\mathbb E_{|P|\,\rm Wilson}\|D_W^{-1}J_x\|_F^2=\infty$ at every origin. The norm includes all sinks and all twelve source columns.

**Conditioning on October output.** For the normalized tag-summed kernel $K(V\mid U)$ at finite stiffness $z\ge0$ and $b$ output bonds, its pointwise bounds are $qA\le K(V\mid U)\le A$ with $q=e^{-2zb}$ and $A=Z^{-b}$, where $Z$ is the one-link noise normalization. The positive tag likelihoods sum to one and each noise penalty lies between zero and two. For a nonnegative fine weight and measurable mark $E$, let $M_E$ be its unnormalized mass and $M_E(V)$ its kernel-pushed density. Integrating the two bounds for $E$ and for its complement yields

$$
q M_E M_{E^c}(V)\le M_{E^c}M_E(V),\qquad
q M_{E^c} M_E(V)\le M_E M_{E^c}(V).
$$

These inequalities include zero masses. Later positive kernels preserve both inequalities by integration. Normalized subsequent pushes also preserve each unconditional mass. The two-sided conditional odds bound uses the first kernel's factor $q$ once. For a nonnegative truncated observable the conditioned expectation is at least $q$ times the original expectation. This comparison propagates through later pushes, and monotone convergence transfers the divergent inverse moments, including the twelve-column second moment at each prescribed origin, to every such output with positive total density. The marks refer to the same original fine Pfaffian throughout.

The lightweight `read_certificate.py` replay recomputed the integer plaquette witnesses and checked the archived shifted-factor error metadata on both fields. The four dense factorizations were supplied by the archived run. `october-sign-sectors-replay.json` records successful elaboration of the four kernel lemmas in both Lean environments.
