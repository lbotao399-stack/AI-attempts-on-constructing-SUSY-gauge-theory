# Bulk pressure in specified topology and Wilson energy

The vacuum and a word that saturates the first allowed chiral degree in a given topology can live on disjoint sets. Here we compare their logarithms per lattice site. The argument covers all compact connected simple global forms, both at trivial flux and with a prescribed center twist. It uses a real finite integral and independent open boxes. It does **not** assume the interacting multiscale convergence estimates.

## 1. Theorem and conventions

Take the group, sectors, word and nonnegative tests of [Chiral sectors](simple_chiral.md). Fix a unit physical four-torus and $N$ sites per axis with even $N\to\infty$, $V=N^4$ and the four spin signs. Write $d$ for the Lie algebra dimension, $L_0$ for the faithful link representation used to price the plaquettes and $l=\dim L_0$. This can be a representation of $G$ on direct links or of the covering group $S$ on lifted links. The bare Wilson coefficient here is $\beta=2l/g_0^2$, with $\beta/\log N$ in any fixed compact subinterval of $(0,\infty)$. The color basis on link logarithms is orthonormal for $-\operatorname{tr}_{L_0}(XY)/l$.

Write $P_p$ for the actual plaquette, corrected by $b_p$ for the lifted model. Let
$$
 s(P)=1-\operatorname{Re}\operatorname{tr}_{L_0}(P)/l,\quad
 R(P)=\sqrt{2s(P)},\quad E(U)=\sum_p s(P_p),\qquad
 d\mu_\beta=e^{-\beta E(U)}\prod_p\frac{w(P_p)}{w(1)}\,dU .         \tag{1}
$$
Thus $R$ is a normalized Hilbert–Schmidt matrix chord. We have removed the same constant from every term. The fixed collar is the one in [Regulator](regulator.md) with the additional simultaneous and center tests as applicable. In particular the ratio in (1) is between zero and one, smooth and equal to one at identity. The index is defined on an open neighborhood of its support.

Let $p(U)$ be the **undivided** fermion coefficient for the chosen class and word, zero off the class, including the vacuum case $q=0$. We can also take a product of such coefficients for finitely many real kinetic blocks with a common minimal seed in the prescribed topology, for example (3) of [the SQCD sector test](sqcd_chiral.md). The word for each block must have precisely the indicated minimal pure chirality, or be empty in an invertible block. Write $p_{\rm free}$ for the product of the corresponding massless vacuum Pfaffians at trivial links on the **untwisted** torus with these spin signs. Define
$$
       Z_p(\beta)=\int p(U)\,d\mu_\beta(U),\qquad
       Z_{\rm g}(\beta)=\int d\mu_\beta(U),\qquad
       \varepsilon_\beta=\beta^{-1/9}(\log\beta)^{8/9}.
$$
In the direct description one may restrict $Z_{\rm g}$ to the same topology. In the lifted description the background is fixed. For comparing different backgrounds use the same link group, representation and collar.

**Result.** For every fixed choice as above, on all sufficiently fine lattices,
$$
 \begin{split}
   \left|\log\frac{Z_p(\beta)}
                           {p_{\rm free}\, Z_{\rm g}(\beta)}\right|
                   &\le C V\varepsilon_\beta,\\
   \frac1V\log\frac{Z_p(c\beta)}{Z_p(\beta)}
                   &=-\frac{3d}{2}\log c+O(\varepsilon_\beta).
 \end{split}                                                       \tag{2}
$$
The second estimate holds also for $Z_{\rm g}$ and is uniform for $c$ in compact subintervals of $(0,\infty)$, keeping $p$ fixed in the two integrals. All such pure-gauge integrals with the same link and collar prescription have logarithms differing by at most $C V\varepsilon_\beta$, even between distinct fixed center backgrounds in the lifted model. The first estimate is unchanged if a fixed power of $N$ multiplies a probe. For the ordinary pure one-gluino theory the unmarked full vacuum in the trivial background also satisfies (2). The upper estimate is unchanged by including all supported zero-index classes, and a single trivial-bundle seed supplies the lower bound.

In particular the laws normalized by $Z_p$ or $Z_{\rm g}$ obey the same large deviation principle for $\beta E/V$ at speed $V$, with rate
$$
      I(y)=y-\alpha-\alpha\log(y/\alpha)\quad(y>0),\qquad
      \alpha=3d/2,\qquad I(y)=+\infty\quad(y\le0).
                                                                    \tag{3}
$$
The error in the mean from $\alpha$ is $O(\sqrt{\varepsilon_\beta})$. We will also prove a [local total variation limit](simple_microscopic.md). These conclusions are in microscopic units and do not give a lower bound independent of $N$ on the unscaled ratio in (2).

We use the strategy of the repository proofs at the revision of [Start](simple_start.md), particularly [Open boxes](../open_box_pressure.md), [Massless rays](../massless_relative_pressure.md), [the four-mode pressure](../charge_four_relative_pressure.md), [the translated-cell comparison](../running_overlap_spectral_density.md) and [the energy law](../running_energy_law.md). We give the estimates here including the different open-box choice, used later for total variation. The gain in the exponent comes from adapting the root in an **upper** estimate and using each link variance in the lower one.

## 2. A common product of Gaussian integrals

Set
$$
       L=\lfloor(\beta\log\beta)^{1/9}\rfloor,\qquad
       H=A L^4\log\beta/\beta
$$
for a sufficiently large fixed $A$. Partition each axis into intervals of lengths between $L$ and $2L$ and take the product boxes. At most $C V/L$ edges cross the boundaries, and at most $C V/L$ faces meet these edges. For fixed lifted $b$ choose separately on each open box a central link cochain with coboundary $b$ there. This exists since the box is contractible. Multiplication of the internal links by that cochain preserves product Haar and makes the internal plaquettes ordinary. The descended fermions do not see the cochain. Outside the box no such trivialization is required.

In a box $\Lambda$ choose a root and the tree of ordered coordinate paths from it, allowing either sense on each axis. Every site other than the root has the parent obtained by stepping toward the root on its last displaced axis. Tree-gauge the links by the path products. Elimination of the tree variables leaves product probability Haar on the remaining edges, by successive group translations. The internal energy is unaffected. External links can be transformed at the same time without changing their product measure.

Let $X_e$ be a Lie coordinate on every internal nontree edge, zero on the tree. Write $B$ for the ordinary oriented curl on the internal faces, and $J_0$ for the density at zero of probability Haar in the exponential chart. Use
$$
   G_\Lambda(u)=\int_{\rm tree\ slice} e^{-u\|B X\|_2^2/2}
                                      \prod_e J_0\,d^d X_e,\qquad
   G_*(u)=\prod_\Lambda G_\Lambda(u).                               \tag{4}
$$
Here and below products of differentials on a tree slice exclude tree edges. The open curl has trivial kernel there since a closed one-cochain on the box is an exact gradient. The integral is independent of the tree. The linear change to another slice is subtraction of a gradient computed by summing along paths in that tree. It preserves $B X$, is integral in each coordinate and has an integral inverse, hence has Jacobian of absolute value one. The number $b_*$ of independent real coordinates in the product satisfies
$$
       b_*=3dV+O_d(V/L),\qquad G_*(c\beta)=c^{-b_*/2}G_*(\beta).
                                                                    \tag{5}
$$
Indeed subtract the crossing edges and one tree edge per nonroot site from $4V$, then multiply by $d$. Restricting the coordinates to balls of radius $\beta^{-1/2}$ gives $G_\Lambda(\beta)\ge\exp[-C L^4\log\beta]$ since the box has $O(L^4)$ faces. This bound also applies with $\beta$ replaced by $c\beta$ in the stated ranges, for one constant fixed before choosing $A$.

## 3. Upper comparison by adapting the root

Write $E_\Lambda$ for internal energy. In the tree gauge the chord of each link is bounded by the sum of at most $6L$ plaquette chords, by interchanging the edge successively with the later coordinate directions on the tree path. The chord is bi-invariant and subadditive. The faces at each interchange in one path are distinct. Thus every root gives
$$
      \max_e R(U_e)\le C\sqrt{L E_\Lambda}.
$$
There is also at least one root for which
$$
                  \sum_e R(U_e)^2\le C L^2 E_\Lambda .             \tag{6}
$$
To see this choose a uniform root. For an edge in direction $\mu$ beginning at $x$, move it past a segment in direction $\nu>\mu$. The $\mu\nu$ faces have coordinates of $x$ on axes before $\nu$, coordinates of the root after $\nu$, and range along the interval between the two $\nu$ coordinates. For any particular such face, on summing over $x$ the coordinates before $\nu$ are fixed and there are at most $2L$ choices at $\nu$. For each later axis the number of $x$ choices cancels the probability of the required root coordinate. Thus the expected multiplicity of a face is at most $C L$. The other $C L$ comes from squaring the path sum. This proves (6), including reversed segments by the same count. Choose a minimizing root with a fixed tie rule. For an upper comparison one can sum the estimates for the possible roots. There are at most $(2L)^4$.

On $E_\Lambda\le H$ all logarithms exist in one fixed chart for large $\beta$. We have $\|X\|_\infty\le C\sqrt{LH}$ and for the chosen root $\|X\|_2\le CL\sqrt{E_\Lambda}$. Using the matrices of $L_0$ with normalized Hilbert–Schmidt norm, Taylor expansion of each plaquette product gives
$$
 \left\|(P_p-1)_p-(dL_0((BX)_p))_p\right\|_2
          \le C\|X\|_\infty\|X\|_2
          \le C\varepsilon_\beta\sqrt{E_\Lambda}.                  \tag{7}
$$
The first inequality uses bounded incidence of edges in faces. The second follows from $L\sqrt{LH}\le C\varepsilon_\beta$. This controls the error relative to the **whole** box energy including when that energy is small. In particular
$$
       \tfrac12\|B X\|_2^2\le(1+C\varepsilon_\beta)E_\Lambda .
$$
The local Haar Jacobian divided by $J_0$ has logarithm $O(|X|_0^2)$ by inversion symmetry and smoothness. Its total upper cost is bounded by $C L^4\varepsilon_\beta$. Dropping the internal collar ratios and changing the Gaussian coefficient to $u/(1+C\varepsilon_\beta)$ therefore bounds the good integral by $G_\Lambda(u)\exp(C L^4\varepsilon_\beta)$, including the root count by increasing $C$. On $E_\Lambda>H$ the integral is at most $e^{-uH}$. For $u/\beta$ in the compact interval choose $A$ in advance so this is at most $G_\Lambda(u)\exp(-c L^4\log\beta)$. Discard all crossing weights for the upper bound, integrate their Haar variables, and obtain
$$
                         Z_{\rm g}(u)\le G_*(u) e^{C V\varepsilon_\beta}.
                                                                    \tag{8}
$$
This bound used every gauge configuration, with no topology constraint needed on its right side.

## 4. A large set in a prescribed sector

Take a fixed smooth minimal connection as in [Minimal kernel](minimal_kernel.md) with the requested class. Denote its sampled links by $U^0$. In each box use **one fixed** ordered tree after the central change of variables of section 2. Fix that gauge also on the sample. In this frame the chords of all internal seed links are at most $e=C L/N^2$, since the seed has uniformly $O(N^{-2})$ corrected plaquettes. Crossing seed links can be arbitrary. The weight and the word are gauge invariant. Set
$$
      U_e=U_e^0\exp X_e,\qquad
      \delta=C_1\sqrt{L\log\beta/\beta} .
$$
Use the star-shaped domain $\mathcal D$ of internal logarithms bounded by $\delta$, internal logarithms incident to a box boundary bounded also by $\beta^{-1}$, and all crossing logarithms bounded by $\beta^{-1}$. Set the internal tree coordinates to zero. The crossing products include the actual central correction after changing internal variables. This convention preserves the exact seed at $X=0$.

For the Gaussian in (4) each real coordinate has variance at most $C L/u$. Indeed the linear tree identity expresses it as a signed sum of at most $6L$ distinct curl coordinates. The covariance of the curl is $1/u$ times the orthogonal projection onto its range. The covariance of a boundary subvector thus has trace at most $C L^4/u$, since it has at most $C L^3$ coordinates. Multiply the normalized Gaussian by $e^{-\beta^3|X_\partial|^2/2}$. Its exact integral is $\det(1+\beta^3\operatorname{Cov}(X_\partial))^{-1/2}\ge e^{-C L^3\log\beta}$. In the tilted Gaussian all variances are no larger and those at the boundary are at most $\beta^{-3}$. By the Gaussian tail and a union bound the box constraints have probability at least $1/2$ there for large $C_1$ and then large $\beta$. The multiplier is at most one, giving a lower bound also for the original Gaussian probability. Pay $O(\log\beta)$ per crossing edge for its log ball with Lebesgue density $J_0$. It follows that for the reference measure
$$
      d\gamma_u=\exp[-u\sum_\Lambda\|B X\|_2^2/2]\prod_e J_0\,d^d X_e,
      \qquad
      \gamma_u(\mathcal D)\ge G_*(u)e^{-C V\varepsilon_\beta},       \tag{9}
$$
where the product now includes crossing logs. The cost per site is $O((\log\beta)/L)=O(\varepsilon_\beta)$.

On an internal face, $P_p-1$ differs from its linear curl in the representation by at most $C(\delta^2+e)$. Thus the change in the squared norm there costs $C(\delta^3+\delta e+e^2)$. The corrected crossing faces are $O(\beta^{-1}+N^{-2})$ from identity. Haar Jacobians give the same chart bounds as before by left translation, and the smooth collar contributes a log loss at most $C V(\delta+e+\beta^{-1})$. Since $\beta=O(\log N)$ and $\beta\delta^3=O(\varepsilon_\beta)$, throughout this domain
$$
                       d\mu_u\ \ge e^{-C V\varepsilon_\beta}d\gamma_u.
                                                                    \tag{10}
$$
This inequality is in the gauge-fixed coordinates. All faces are in the positive simultaneous cap along the segment from the sample. They therefore retain its class. Equations (9)–(10) already give the pure-gauge lower comparison for the requested topology.


## 5. Spectral estimates for a fixed finite list of kinetic blocks

Let $D$ be one such half-overlap in a unitary representation of dimension $a_c$. Write $\sigma_j$ for its increasing singular sequence and $s_j^0$ for that at trivial links. We will use the following upper estimate on the entire supported shell $E(U)\le A_1 V\log\beta/\beta$, with $A_1$ sufficiently large and fixed:
$$
          \left(\frac1V\sum_j|\sigma_j-s_j^0|^2\right)^{1/2}
                   \le C(\log\beta/\beta)^{1/6}.                    \tag{11}
$$
To verify it, repeat the open boxing with sides $b$ to $2b$, $b=\lfloor(\beta/\log\beta)^{1/3}\rfloor$. Apply (6) to every box, using original chords, without any small-energy hypothesis on an individual box. The represented link difference in normalized Hilbert–Schmidt norm is bounded by a fixed multiple of the chord by smoothness and faithfulness of the pricing representation. In the lifted case use the descended representations, insensitive to central changes on the boxes. The sum of squared represented link differences from the free links is at most $C(b^2 E+V/b)$, the last term for all crossing links. The spin signs are the same in both stencils. This bounds the squared Hilbert–Schmidt difference of the Wilson matrices by the same expression with a new constant. The Hermitian Wilson kernels are uniformly gapped. Their signs are Lipschitz in Hilbert–Schmidt norm there, for example by writing the differences in the two eigenbases, using the scalar divided difference between their eigenvalues, bounded by the reciprocal gap. The singular-value displacement is bounded by the matrix Hilbert–Schmidt difference by the singular-value Hoffman–Wielandt inequality. This proves (11).

The free spectrum has gap at least $c/N$ and count at most $CV(t+1/N)^4$ below singular value $t$. Indeed its only symbol zero is at momentum zero, with linear singular value there, and the spin grid has a half-step shift in all directions. Thus
$$
       \sum_j(s_j^0)^{-2}\le C V,\qquad
       \log p_{\rm free}\ge-CV .
$$
For the sampled smooth seed the same inverse-square bound holds **after omitting its kernel**. The first positive singular value is at least $c/N$ by (7) of Minimal kernel. Its count through $t$ is bounded by $C V(t+1/N)^4$ as follows. The covariant Laplacian $\mathcal L=\tfrac12\sum(1-T_\mu)^*(1-T_\mu)$ on the spin-color lattice has
$$
          \operatorname{tr}e^{-u\mathcal L}
                    \le C V(N^{-1}+u^{-1/2})^4\qquad(u>0).
$$
Expand its heat kernel as the unweighted nearest-neighbor random walk with the unitary transports along its paths, then dominate the diagonal trace by $4a_c$ times the scalar periodic diagonal. In one dimension this is at most $N^{-1}+C/\sqrt u$ by summing $e^{-8u k^2/N^2}$ over representatives $|k|\le N/2$. Tensor over the four axes. By (8) of Minimal kernel the low-singular subspace of $D$ has $\mathcal L$ form at most $14t^2+C/N^2$. Use min–max and the last bound with $u=(t+1/N)^{-2}$. Integrating the count from the first positive value proves the inverse-square estimate.

For the pure chiral density set $b_0$ equal to the number of **complex** zero modes required by the word in this block. By (5) of Chiral sectors the upper bound on this part of the density is a constant times $\prod_{j>b_0}\sigma_j^{1/2}$ on its nonzero set. For the log difference from the free value use concavity:
$$
    \sum_{j>b_0}(\log\sigma_j-\log s_j^0)
                 \le\sum_{j>b_0}\frac{|\sigma_j-s_j^0|}{s_j^0}
                 \le CV(\log\beta/\beta)^{1/6}.                     \tag{12}
$$
Deleting the first $b_0$ free values costs at most $C\log N$ since $b_0$ is fixed. At the smooth sample use the inverse-square bound for its positive spectrum for the reverse inequality, taking $\sigma_j$ in the denominator instead. The compressions of the fixed profiles have uniform positive lower bounds there. Thus on the shell
$$
         p(U)\le p_{\rm free}\,e^{C V\varepsilon_\beta},\qquad
         p(U^0)\ge p_{\rm free}\,e^{-C V\varepsilon_\beta}.          \tag{13}
$$
All the constants can include the finite list of real representations and profiles. No cap on $\log 0$ is used in (12), which is only taken on the nonzero set. The integration outside the shell has cost at most $C\exp(-u A_1 V\log\beta/\beta)$ since all singular values are at most one and the mixed determinant is bounded by the profile constant. Choose $A_1$ so large that this is at most $p_{\rm free} G_*(u)e^{-V}$ by (4) and the free bound. This proves the fermionic upper comparison.

## 6. A lower comparison despite exact zeros on real rays

Along any logarithm array in $\mathcal D$ put $U_e(z)=U_e^0\exp(z X_e)$ with algebraic inverse on the reversed edges. On $|z|\le4$ the Wilson kernel differs by $O(\delta)$ in operator norm from that of the seed, by the fixed stencil and unitary seed transports. The same holds for its square, with lower squared gap at least $1/2$ at $z=0$. The resolvent difference for $(H(z)^2+t^2)^{-1}$ is bounded by $C\delta(1+t^2)^{-2}$ for all real $t$. Integrating $2H(z)(H(z)^2+t^2)^{-1}/\pi$ on $t\ge0$ defines a holomorphic continuation of the sign, and
$\|D(z)-D(0)\|\le C\delta$. The charge-skew identity continues from real $z$. The **word integral at fixed links**, without its gauge weight or indicator, therefore has a holomorphic continuation $p_X(z)$. On $[0,1]$ it is the coefficient $p$ since the sector stays fixed.

We give the relative upper bound in this continuation. In one block the fixed-degree word contains at most a polynomial in $V$ many complementary Pfaffians with bounded coefficients, deleting up to $b_0$ indices. This is immediate by expanding the scalar and paired quadratic terms of (2) of Chiral sectors. For any such compression, the largest ordered singular values are bounded by those of the whole matrix, and the latter by the seed singular values plus $C\delta$. Hence each Pfaffian modulus costs at most
$$
                (1+C\delta)^{b_0/2}
                      \prod_{j>b_0}(\sigma_j(U^0)+C\delta)^{1/2}.
$$
For a product multiply the inequalities. The omitted zero directions have only cost the finite factor displayed. By (5) of Chiral sectors at the seed and the positive inverse-square bound,
$$
   F_X(z)=p_X(z)/p(U^0),\qquad
   F_X(0)=1,\qquad \sup_{|z|\le4}\log|F_X(z)|
                    \le C(\log V+V\delta)=:M .                     \tag{14}
$$
In particular $M$ is much smaller than the extensive negative logarithm that a direct absolute bound on the Pfaffian could cost.

Take $a=\beta^{-1/6}$. For completeness Jensen's zero count on a zero-free circle of radius between $7/2$ and four bounds the number in $|z|\le3$ by $C M$. Factor the zeros inside a zero-free circumference of radius $R'\in(2,3)$ by Blaschke factors for that disk. The remaining holomorphic quotient has log modulus at most $M$, nonnegative at zero and harmonic on the disk. Harnack applied to $M$ minus this logarithm bounds it below by $-C M$ on $[0,1]$. Each removed factor for a zero $z_j$ has absolute value at least $|t-\operatorname{Re}z_j|/4$ on this interval. Its mean log on $[1-a,1]$ is at least $\log a-C$ by rescaling the real interval. Exponentiating the mean by Jensen and using real nonnegativity gives
$$
       \frac1a\int_{1-a}^1 p_X(t)\,dt
                 \ge p(U^0)\exp[-CM(1+|\log a|)] .                  \tag{15}
$$
This is uniform in the actual direction $X$. No determinant of the physical overlap was inverted at a zero.

Integrate (15) against $\gamma_u$ on $\mathcal D$. At fixed $t$ on the left change variables to $Y=tX$. The image is in the same domain, the original quadratic weight at $Y/t$ is bounded by the one at $Y$, and the Jacobian is at most $(1-a)^{-4dV}$. The word is nonnegative on the real segment. This proves
$$
             Z_p(u)\ge p_{\rm free} G_*(u)e^{-C V\varepsilon_\beta}
$$
using (9), (10), (13) and $a+(M/V)(1+|\log a|)=O(\varepsilon_\beta)$. Together with the upper estimates this proves the first assertion of (2). All costs hold uniformly on the stipulated compact sets of $u/\beta$ using the **same** chosen boxes. Equation (5) now proves the second assertion.

## 7. Consequences for the energy and the pressure

For the law normalized by either integral set $Y=\beta E/V$. From (2) the limiting cumulant per site at speed $V$ is $-\alpha\log(1-t)$ for $t<1$, with error $O(\varepsilon_\beta)$ locally uniformly there. Convexity bounds the derivative at zero by the two secants of width $\sqrt{\varepsilon_\beta}$, proving the mean estimate. For $y>0$ tilt by $t=1-\alpha/y$ and use two small opposite further tilts. Exponential Markov on the two sides of $y$ proves exponential concentration about $y$ under the first tilt, by strict differentiability there. Undo the tilt on $|Y-y|<\eta$ for the local lower bound. Markov on this interval at the original tilt gives the matching upper bound as $\eta\downarrow0$. Near zero take arbitrarily negative fixed $t$ and at infinity use any positive $t<1$ for exponential tightness. Finite coverings on the intervening compact sets give (3), as in [the energy calculation](../running_energy_law.md).

For a single real block of dimension $a_c$ the limit of $\log p_{\rm free}/V$ is
$$
      a_c\int_{[-\pi,\pi]^4}\log A(p)\,\frac{d^4p}{(2\pi)^4},\qquad
      A(p)=\tfrac12(1+k(p)/\omega(p)),\quad
      k(p)=\sum_\mu(1-\cos p_\mu)-1,\quad
      \omega^2=k^2+\sum_\mu\sin^2 p_\mu .
$$
The full spin multiplicity four combines with the half power on the singular values and the square in $A$. Truncate the log near zero, use Riemann sums and then remove the cutoff by the free counting bound of section 5. For several kinetic blocks add these terms. This is a leading bulk statement. In particular the error in (2) is subextensive but need not tend to zero in absolute size.
