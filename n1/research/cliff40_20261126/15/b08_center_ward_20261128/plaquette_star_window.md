# The signed Ward estimates down to bare mass $-g_N^2/720$

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), original Wilson–Majorana B08.3, $3\mid N$, $g_N^2=K_0/\log N$, $\beta=4/g_N^2$. At every sufficiently large physical period, the [signed center reduction](separated_center_sources.md), [local clovers](local_center_sources.md), [64 flux sectors](center_flux.md) and [low-frequency October measurement](reviews/october_local_plaquette.md) hold on
$$
 -g_N^2/720\le m\le1/2592 .
$$
In their estimates replace the old real-part gap $u$ by the box lower bound $d$ below, set $b=m+d$, and use the exceptional probability constructed here. In particular $b\ge c g_N^2$ with an $N$-independent $c>0$. The bounds hold after intersecting with the original physical cap. A separate consequence gives a necessary negative bare-mass shift for any polynomially visible odd separated channel.

The [earlier October forest theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md) already controls the ordinary bare and funded clamped masses down to $-3g_N^2/25$. The calculation below supplies direct control under each unforced absolute coordinate minor or comass with arbitrary initial signed plaquette stiffnesses of magnitude at most $\beta$, including zero. The [fractionally tilted forest proof](forest_center_window.md) handles the center comparisons on the deeper interval.

## The 24 faces through a site

Take all six coordinate planes and all four signed quadrants of their unit squares based at a site $x$. Write $R_i$ for parallel transport in the adjoint representation around the $i$th based square, $n_i$ for its unit rotation axis and $a_i=\|R_i-I\|$. Give an identity rotation any measurable unit axis. The two outer edges opposite $x$ in each square belong to this square alone among the 24; at least one is spatial. Thus even when all temporal links are fixed each test has a distinct private spatial link. Let $s_x$ be the least singular value of the vertical stack of the 24 matrices $R_i-I$. With $M=\sum_i a_i^2 n_i n_i^T$ and $T=\operatorname{tr}M$ (sums here range over the 24 based faces),
$$
 s_x^2=T-\lambda_{\max}(M),\qquad
 \frac1T\sum_i a_i^2\sum_j|(R_j-I)n_i|^2
 =T-\frac{\operatorname{tr}(M^2)}T\le 2s_x^2 .
$$
For $T=0$ all displacements vanish. Hence on $Ds_x^2\le t$ some tested axis $n_i$ has total squared displacement at most $2t/D$ under the other 23 rotations.

For any absolute coordinate minor or complementary comass, the transported image of a fixed unit vector, conditional on all other links, has density at most $D=(219/41)(3\beta+4)$ against uniform sphere probability. The proof uses the original [single-link polynomial evaluation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/planar_wilson_link_density.md) at Gaussian precision $73/41$ as verified in the separate review. The staple bound $6\beta$ permits arbitrary signs and removed plaquette couplings. Fix the candidate axis by conditioning on its private bond as well as the common exterior. Under sphere probability the squared chord has uniform distribution on $[0,4]$. Successive conditioning on the 23 other private bonds bounds the chance that their scaled squared chords have a small sum by the corresponding chance for independent uniform variables on $[0,4]$. Indeed each conditional distribution function is bounded above by $\min(1,v/4)$ at scaled squared chord $v$; averaging preserves this bound when some bonds have already been integrated. Apply it successively to the decreasing indicator of a small sum, then sum over the 24 candidate axes.

Let $F_{23}$ denote the distribution function of the sum of 23 independent uniform $[0,1]$ variables. With $(w)_+=\max(w,0)$, inclusion-exclusion on the simplex gives
$$
 \Pr(Ds_x^2\le t\mid\text{exterior of the private bonds})
 \le24F_{23}(t/2),\qquad
 F_{23}(v)=\frac1{23!}\sum_{k=0}^{23}(-1)^k{23\choose k}(v-k)_+^{23}.
$$
For $Y_x=\min(91/5,Ds_x^2)$ the lower bound on its conditional mean is
$$
 H=\frac{91}{5}-\frac{48}{24!}\sum_{k=0}^{9}(-1)^k{23\choose k}
              (91/10-k)^{24}>\frac{171}{10}.
$$
The same proof with the published density $18\beta+24$ already gives a lower endpoint $-g_N^2/809$. [Exact incidence, volume and threshold replay](check_plaquette_star.py)

## Accretivity with arbitrary sparse Wilson tilts

Use disjoint Neumann boxes of side lengths between $L$ and $2L$ in four dimensions and set $d=(H-4z)/(192D)$ for fixed sufficiently small $z>0$. Take $L=\lfloor c_0 z/\sqrt d\rfloor$ with $c_0>0$ small and fixed. A vector of unit squared norm and covariant Neumann half-Laplacian energy at most $d$ has length function $f$ with $\|f-\bar f\|_2^2\le2L^2d$, by the product Neumann gap and the scalar triangle inequality. In a box of volume $v$, this implies $\|f-v^{-1/2}\|_2\le 2L\sqrt d$ and $\sum_x|f_x^2-1/v|\le4L\sqrt d$. For a spinor, the least-singular inequality applies separately to every color component vector in each spin slot.

At each interior vertex telescope each four-edge plaquette displacement and use Cauchy–Schwarz. Every unoriented bond belongs to six geometric plaquettes, with four choices of base corner per plaquette. The factor four in the telescope and the factor two in the original half-Laplacian give
$$
 \sum_{x\ \mathrm{interior}}s_x^2 f_x^2\le 4\cdot(6\cdot4)\cdot2d=192d .
$$
Omit one boundary layer, extend $Y_x$ by zero there, and choose $c_0$ so that $4(91/5)L\sqrt d\le z$. The average of $Y_x$ over the box is at most $192Dd+z=H-3z$ on a low vector. The omitted boundary fraction is $O(1/L)$, so the interior average is below $H-z$ eventually. Split the interior vertices into $3^4$ residue classes in box coordinates. Stars in one class have disjoint bonds. Each class has at least $v/162$ vertices for large $L$. Iterated conditional Hoeffding bounds the probability of this low average by $81\exp(-c_1L^4z^2)$ with $c_1>0$ independent of the tilt and spin structure. The event of a low empirical average uses only based adjoint plaquettes. On its complement in **every** box, dropping the nonnegative crossing bonds gives $\operatorname{Re}D_W(0)>dI$ simultaneously for every spin seam. The probability of the exceptional union is at most $81 N^4\exp(-c_1 L^4z^2)$ under each absolute minor or vacuum. It is bounded by $\exp[-c_2(\log N)^2]$ eventually.

Since $Dg_N^2\to2628/41$ and $720(171/10)\cdot41>192\cdot2628$, one fixed $z>0$ gives the stated uniform $b$ margin. The original proof compares spin-seam vacuum factors by $E_N=384N^3e^{-Nb/16}/b$ on the common good event, then pays each exceptional probability against the same absolute source law. This proves every required signed tilt with the new $d$. Under the coordinate-minor measure, its bad integral is at most the exceptional probability divided by its complement times **that same minor's good integral**. No division by a signed source integral is made.

## Necessary mass shift for separated fermionic signals

Consider an original fixed-degree separated insertion with an odd number of fermion coordinates in each of two clusters separated in time by at least $\rho N$ for fixed $\rho>0$, bounded gauge factors, and at most polynomially many terms with polynomial coefficients. On the common good set, every Wick pairing has a cross-cluster inverse. Conjugating $D_W(m)$ by the exponential of periodic time distance times $\log(1+b/4)$ changes its norm by at most $b/2$, so that cross block has norm at most $(2/b)e^{-\rho N\log(1+b/4)}$. Every other pair costs at most $1/b$. Pay the exceptional integral against the absolute good integral of the same coordinate minor as above. The normalized separated channel has modulus at most a polynomial in $N,1/b$ times $e^{-\rho N\log(1+b/4)}$. This bound allows the actual bounded October likelihood or additional gauge marks; to normalize a posterior restore its signed vacuum lower bound.

If on some sequence the modulus of such a physical channel exceeds $N^{-p}$ for fixed $p$, then along that sequence
$$
 \limsup \frac{m_N}{g_N^2}\le-\frac{41H}{192\cdot2628}<-\frac1{720}.
$$
Indeed if the upper limit were larger, choose fixed $z>0$ sufficiently small along a violating subsequence; then $b\ge c g_N^2$, and the exponential beats every allowed polynomial. This is a necessary condition for a polynomially visible separated channel with these hypotheses. A ratio of two rapidly vanishing Ward polynomials can have a finite limit. Its admissible zero still requires their relative signed estimates.

[Independent 24-face count, optimized planar density and spin-seam audit](reviews/plaquette_star_window.md)
