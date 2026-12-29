# The light limit of the unpinned hypermultiplet construction

Use the [full charged hypermultiplet integral](hyper_lattice.md), including the scalar mass $t>0$ and the original principal spinors. No pin or external direction is imposed. We derive the weak **global** BV identity with both supersymmetry ghost columns in the following order:
$$
    t\downarrow0\ \text{first at each box},\qquad
    n\to\infty\ \text{even},\quad a\to0,\quad
                  L=na\to\infty,\quad g^2n^4\to0.                  \tag{1}
$$
Here $a$ is the spacing, $n$ is the side, and $V=n^4$. For example $a=n^{-1/2},g=n^{-3}$. The soft step can be selected diagonally in the finite integrals. This limit samples the large scalar branches of [Hyper mass](hyper_mass.md). Its light fields are free, with an explicit vacuum mixture. It does not replace the problem of constructing the interacting theory near a prescribed finite scalar expectation.

## 1. Multiplets and moduli

Use the largest dimension $m$ computed in [Counting (2)](hyper_branches.md) and, among those branches, the largest stabilizer dimension $h$ in [Selection (2)](hyper_selection.md). Put $r=(m-2h)/4$. The result is
$$
   \boxed{\quad h\ \text{abelian vector multiplets and}\quad
                      r\ \text{neutral full hypermultiplets} .\quad}           \tag{2}
$$
The multiplicities are for $\mathcal N=2$. Retain the modulus $\widehat q$ with probability given by the normalized (2) of Selection on all the indicated regular pieces. Use the frame prescriptions there and in [Hyper tangent (1)–(4)](hyper_tangent.md). The limiting light law in these bases is independent of the modulus. The compact holonomies, if kept as bounded spectators continuous in the torus variables, have the conditional law specified in Selection (3)–(4). They are not included as local fields.

For $SU(N)$ with $f$ defining pairs the result in (2) is
$$
 \begin{array}{c|c|c}
          &h&r\\ \hline
  f<2N-2,\ p=\lfloor f/2\rfloor &N-p-1&p(f-p)\\
  f\ge 2N-2 &0& N f-N^2+1 .
 \end{array}
$$
For $U(N)$ use $p=\min(N,\lfloor f/2\rfloor)$, $h=N-p$ and $r=p(f-p)$. For the two-charge-torus example in Selection section 1 the result is two vector multiplets. At finite cutoff before the second limit there is also leading soft mass on the fully broken branch in that example.

Use the independent-smear test class and field scalings (3) of [Extended continuum](extended_continuum.md). More explicitly take $u'_x=u_x-\bar u$ in the real horizontal coordinates of [Hyper moduli](hyper_moduli.md), with $\bar u=V^{-1}\sum_x u_x$. Use its internal scalar coordinates divided by $a$, principal spinors $p/(\sqrt2 a^{3/2})$ and partners $\xi/(\sqrt2 a^{3/2})$. Measure torus curvature by the logarithm in a smooth chart divided by $ga^2$ or by the restricted physical clover, with no bare logarithm of an individual link in the physical tests. Smear with $a^4$ sums supported in the growing interior. Keep fixed finite products with independent smooth compact tests, derivatives by summation by parts and the covariant changes of frame for all readings.

For each vector multiplet the covariances are exactly [Extended continuum (4)](extended_continuum.md) in the two-spinor restriction. For each hypermultiplet take the other two spinors and two complex scalars from that same formula in its four-spinor version, independently. Indeed in a basis with $J_0$ as in Hyper tangent (3) a neutral hypermultiplet is precisely a pair of free chiral fields. It can be read in the hyper slots $2,3$ of the free four-column system. To see the latter equivalence directly, for a color with two entries $u=(u_1,u_2)$ the auxiliary hyper embedding is $(u,J_0 u)/\sqrt2$. Its two real-color projections onto the two-column systems are $(u_1,-u_2)/\sqrt2$ and $(u_2,u_1)/\sqrt2$, related by a right-angle rotation on columns $2,3$. This rotation preserves the eight-ghost restriction and the free actions. The combined isometric embedding thus gives exactly one copy. The algebraic partners vanish on these smears.

## 2. Source and divergence

In local coordinates at a generic point the vector entries of $q$ range over an open subset of $\mathfrak h^2$, and the hyper entry obeys the zero equations of (1) of Counting. The projection to $\mathfrak h^2$ is a submersion. One may use a local product chart by taking a slice for the hyper entries under the centralizer of $\mathfrak h$, as in Counting. Its section can be chosen independently of the two generic vector entries. In taking the first limit use the centering $u'$ above and in this chart change the vector part of the modulus by its mean offset divided by $s=t^{-1/2}$. Leave the hyper part of the modulus unchanged before multiplying the whole point by $\sqrt V$. This is a base change with the corresponding odd cotangent lift. It gives the same limiting $\widehat q$ as in Selection, since $s$ tends to infinity at the fixed cutoff.

Carry the subtraction (2) of Hyper moduli through this change with the **new** vector background. The exact difference in the subtracted source is
$$
      K'_s-K_s=-g\sum_x\langle c^*_{H,x},V_x^i B_i(\bar u)\rangle .
$$
The leading new scalar velocities are $f_x-\bar f$, and $s c_H$ in (1) there uses $B_i(u'_x)$. The finite contact on the right of Hyper moduli (3) becomes
$$
            C'_*=-g\sum_x\langle c^*_{H,x},V_x^i B_i(\bar f)\rangle .           \tag{3}
$$
Indeed the differentiated mean adds exactly $\bar f-f_0$ in the vector slots of (6) there. The fixed-box estimates also control the inserted exponential of the offset at every fixed formal degree by their polynomial weights. The gauge link term is zero for rigid ghosts as before.

Use constant commuting $\zeta=(\zeta^0,\zeta^1)$ and odd translations $\beta$ with lattice coordinates $z=\zeta/\sqrt a,\ \tau=\beta/a$, the full odd abelian gauge ghost with $c_H=g c$, and duals as in [Extended continuum (8)](extended_continuum.md), including $c_H^*=a^4 c^*/g$. Ghost variables are external. The limiting vector law is exactly (5) there per color. For each hypermultiplet use
$$
 \begin{aligned}
       \mathsf s B_I &= T_I\Psi+\beta^\mu\partial_\mu B_I,\\
       \mathsf s\Psi &= t^{\mu I}\zeta\,\partial_\mu B_I
                                       +\beta^\mu\partial_\mu\Psi ,
 \end{aligned}                                                     \tag{4}
$$
in its free hyper slots with common Clifford conventions. Here $I$ runs over the four hyper coordinates only; on the right for $T$ and $t$ use the embedding just described. The spin Hessian is the corresponding hyper block of $M_{\rm light}$ in [Hyper tangent (5)](hyper_tangent.md). Use one common $\mathsf s\beta^\mu=V^\mu,\ \mathsf s\zeta=0$, zero velocities on the passive modulus and the algebraic partner fields. Take the signed cotangent lift of all these rows and the quadratic spin term with coefficient $1/2$ on canonical duals, denoted together by $S_\infty$. Then
$$
             \Delta_\infty(\rho_\infty e^{S_\infty})=0              \tag{5}
$$
with the same weak trace as [Extended continuum section 4](extended_continuum.md). Here $\rho_\infty$ denotes the indicated mixture of the free field readings.

## 3. Proof and domain of (5)

Begin with (3) of Hyper moduli on compact regular cutoffs in the numerator. Normalize by the full vacuum, which has a strictly positive leading coefficient by Hyper mass. Apply its projection and the subtraction just described with the physical field and source units already prescribed. We first get the light expression of Hyper moduli, including (3) here, now with the centered offsets and scalar duals. The following estimates apply after that step.

* The real centered scalar covariance is the inverse of the periodic graph Laplacian off constants by the rooted Gaussian change of variables. The physical bound is $C/|p|^2$ off the zero Fourier mode in the centered zone. The projected spin law is [Hyper tangent (6)](hyper_tangent.md) times the physical scalings. The $B_N$ terms are contact multipliers of size $O(a)$ and the $J_N K_D$ terms tend to zero against smooth tests, uniformly in the frame by [Two spinors section 3](principal_spinors.md). This uses the AP shifts near all fifteen extra corners as well as the zero corner. The surviving spin covariance is the canonical $\slashed\partial\mathcal G\, C^{-1}$ with $\mathcal G(x)=1/(4\pi^2|x|^2)$. There is no substitution of a summed spinor into the microscopic $Q$ table.
* The terms involving a scalar mean in a velocity pair a constant spin test of physical $L^2$ norm $L^{-2}$ with the spin covariance of operator norm $O(L+a)$, including the corners, as in [Principal continuum section 2](principal_continuum.md). Thus even a mean against one fixed smooth external test costs $O((L+a)L^{-2})$. The translation part has mean zero by periodicity. This also handles the vector term (3), which has a bounded smooth external coefficient after (8) of Extended continuum. The average of each projected smooth scalar dual brings the same zero-mode removal. All these costs tend to zero.
* For the curvature and its source use [Selection (5)–(6)](hyper_selection.md) and Extended continuum section 3. The comparison error for the actual complementary determinant is $O(g n^2)$. The errors for the compact clover, the transported projections and the tests of the differentiated logarithm are as in that proof because the remaining torus is central. The space of physical curvature readings involves only the curl. The divergence in a local link coordinate is moved onto the physical test by Haar integration by parts. In the $c,c^*$ term the sole dependence on $c$ is the inhomogeneous gradient in the link velocity, giving the divergence of a smooth link test. All spin, scalar and ghost terms reduce to Riemann sums or independently smeared linear entries, including the field-independent spin contact. The geometric constants in the gauge estimates can be taken simultaneously over the finite list of types in Selection.

The indicated weak trace is the one obtained by moving the physical base derivatives onto the test polynomial with graded signs, keeping the dual derivatives on the density and the formal ghost derivatives in the same finite coefficients. The bounds give its convergence by the product expansion. In particular the weak reading retains the derivative of the **entire** complementary density in the original compact identity. For the limiting proof of zero take a common symmetric set of nonzero periodic Fourier modes, as in [Extended abelian (6)](extended_abelian.md). The vector blocks use the triangular ghost change there to give the covariant representative. Each hyper block is separately closed in this eight-ghost restriction: $V^I$ vanishes in hyper directions, $Q$ preserves the hyper slots and the spin matrix has no off-block part. The action, square and spin equation calculation on the hyper slots therefore gives (5) on that block with the same translation ghost. Equivalently set the free vector velocities and fields to zero in the independent hyper equations. One common translation-ghost term cancels the sum of the translations on all letters via the graded product rule. The finite traces vanish, with the longitudinal derivative absent as in Extended continuum section 4. Taking the bounds off these auxiliary modes and then increasing the period gives exactly the finite pairings of the limiting weak trace. This proves (5); no claim is made about a trace on all singular composites.

For the passage out of the charts the finite-cutoff source statement means a chart-supported reading with a controlled exhaustion. Use cutoffs on $\widehat q$ in generic regular patches. All pairings in the limiting fields are uniformly bounded there, since they use orthonormal frames, the above uniform spin estimates and the finite list of gauge estimates. The limiting probability of the omitted parts can be made arbitrarily small by Hyper mass and Selection. The transition between frames can depend on the passive modulus. The extra velocity of any such change is zero after the first limit by Hyper moduli (6). For a compact cutoff, differentiating the cutoff in the density differential also costs $O(s^{-1})$ at fixed box. The one large term multiplying a modulus velocity was already retained in (3). Thus there is no requirement to choose a global section extending across a wall.

One diagonal in the original integrals is obtained as in [Extended continuum section 5](extended_continuum.md). At the $j$th fixed $n,a,g$ choose a finite patch cutoff with discarded limiting mass below $2^{-j}$, after adjusting this tolerance for the desired bounded tests. Include all coefficients up to order $j$, with the full vacuum, the finite number of placements and the desired bounded smooth test seminorms. Use (3) of Hyper moduli on each patch, with (2)–(3) here, to choose $s_j$ large enough that the total absolute comparison error divided by the positive leading vacuum is below $2^{-j}$. Impose also $s_j\ge j$ and the same denominator tolerance. The order and placement bounds may exhaust any fixed smooth test class by controlling the finite sums of the absolute test weights before choosing $s_j$. This proves the stated diagonal, without a uniform-in-volume bound for the first soft comparison.

## 4. Charges on the resulting sector

The limiting Maxwell and neutral chiral Fock spaces and their local currents are those of [Extended abelian sections 1–3](extended_abelian.md) restricted to the two commuting ghost columns. For the hyper slots the ordinary free current uses the four hyper indices of (4) with only the mixed spacetime derivatives nonzero. The restriction is closed as just used in the finite-mode proof. Its reflection, contact, enclosing action and polarization follow by restricting the corresponding independent one-particle subspaces. The eight real supercharges are the graded sums over the $h+r$ multiplets. They satisfy Extended abelian (5) without a central charge on the neutral local space. Wick currents here are defined on the limiting free fields by splitting, with their ordinary free contacts. This makes no claim about a bare coincident lattice current.

Keeping the modulus gives the direct integral of these Fock spaces with the probability (2) of Selection. Use the associated family of vector and quaternionic frames on the regular quotient, with the group of frame changes acting on the fiber as in Hyper tangent. On a measurable trivialization the charges are the same multiplication operators in momentum on each fiber. They have the common smooth energy core and the usual closed extensions there. Intrinsic tests use simultaneous frame changes. If all smooth compact local sections and modulus cutoffs are included, their span is dense by local Gaussian density and a countable measurable chart partition. Constants in the field coordinates give the entire vacuum subspace of square-integrable modulus functions in this reading. The statement does not assert uniqueness of a vacuum across moduli or any charged soliton algebra.
