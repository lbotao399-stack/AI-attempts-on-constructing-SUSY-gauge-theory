# Improved physical projection on the original tile

Use the conventions and source map in [README](README.md). On the fixed
compact lift take the twelve $Y,P_{\rm pol}$ columns in F (14), all
four spin coordinates and arbitrary unit $C^1$ profiles. Work at
fixed sufficiently large physical side $d$ as the cutoff goes to zero.
Let $V=N^4$, $M=n^4$ for the tile, $L=\lfloor\beta^{1/12}\rfloor$,
$\ell=1+\log\beta$ and
$$
 \rho=(\ell/L)^{1/2},\qquad b=\lfloor\beta^{1/48}\rfloor,
 \quad t=\beta^{-1/10},\quad \Pi_t=\mathbf1_{[0,t]}(|D|).
$$
Constants can depend on the lift and $d$. The conclusion holds for each
closed external $B$ and the original all-AP operator. In particular
$\rho=o(\beta^{-1/60})$.

**Claim.** There is a common good event with exceptional cost
$$
 \frac1{z_h}\int_{\rm bad} C(u)\,d\mu_B\le e^{-c_d V\rho^2},\qquad
 C(u)=\prod_{j=1}^{6V}\max(\sigma_j,u),\quad u=\beta^{-1}.
 \tag{1}
$$
Here and below $\sigma_j$ is counted once per skew pair. On the complementary good event
$\|v\|\le C$ and $\|\Pi_t v\|\le C\rho$ simultaneously for the physical
profiles, including their complex conjugates. More precisely split the
tree boxes of side comparable to $L$ into rectangular subboxes of sides
between $b$ and $2b$. For **any** spin profile $g$ supported in the tile
with a fixed physical interior margin, of supremum norm at most $A$ and
oscillation at most $J$ within each subbox,
$$
 \|v(g)\|\le CA,\qquad
 \|\Pi_t v(g)\|\le C(\rho A+J),\qquad
 v(g)_{x,\alpha,c}=a^2 g_\alpha(x)h_{I,p,c}(x).                               \tag{2}
$$
The constants are independent of the number of profiles. The bound for
a unit $C^1$ profile uses $A\le1$, $J\le C ab$. No spectral gap at zero
is imposed.

## 1. Gaussian estimates without smoothing the polar map

The following elementary Gaussian product inequality is useful here.
Let $X_x$ be a finite centered jointly Gaussian list, each with
nonsingular marginal covariance $\Sigma_x$. Suppose the full covariance
is at most $p\,{\rm diag}(\Sigma_x)$ as forms, $p\ge1$. Then
$$
 E\prod_x f_x(X_x)\le\prod_x(E f_x(X_x)^p)^{1/p}                   \tag{3}
$$
for nonnegative measurable functions. To verify it, whiten each
marginal and write $X_x$ in whitened coordinates as $B_x Z$ with $Z$
standard Gaussian. Then $B_x B_x^*=I$ and
$\sum B_x^*B_x/p\le I$ by the covariance bound. Write $P_s$ for the
Gaussian Ornstein–Uhlenbeck semigroup, $L_0=\Delta-z\cdot\nabla$
for its generator and $u_x=\log P_s f_x^p$. Differentiate
$E\exp(U)$ with $U=\sum_x u_x(B_x Z)/p$. The generator commutes with
the marginal pullbacks, and $\partial_s u_x=L_0u_x+|\nabla u_x|^2$.
Integration by parts gives the derivative
$$
 E e^U \left(\sum_x|\nabla u_x|^2/p-|\sum_x B_x^*\nabla u_x/p|^2\right)
 \ \ge\ 0
$$
by the displayed operator bound. The endpoints at zero and infinity
give (3). One can first use smooth functions bounded above and away
from zero with bounded derivatives, then truncate and approximate in
each marginal $L^p$, taking a jointly almost sure subsequence and using
Fatou. Singular joint covariances are allowed.

Use the independent box Gaussians of A/slice chart §2 and W/planes
§§2–3, before returning to the pure tile. On all interior sites $I_Q$ (one site from every boundary, all leaves internal)
let $X_x$ be their $3$ by $6$ scaled linear clover. The complete
covariance has bounded operator norm since the curls are a scaled
orthogonal projection followed by bounded-multiplicity four-leaf
averaging. Each site's covariance is bounded below uniformly by the
private-bond argument of W/planes §2, with three independent colors.
Thus (3) has a fixed $p$, independent of all lattice parameters.

For a scalar coordinate $Z_x$ of $X_x$ or its row polar factor
(zero at rank loss), $E Z_x=0$ by sign symmetry. Each has
$E e^{s Z_x}\le e^{Cs^2}$ by the Gaussian formula or boundedness
and symmetry. Consequently
$$
 E\exp(\sum a_x Z_x)\le \exp(Cp\sum a_x^2)
$$
for all real $a_x$. This also bounds the norm of the list of subbox
means. Pad by zero off $I_Q$ and let $P$ be ordinary orthogonal
averaging on **all sites** of each subbox, of total rank
$k\le CM/b^4$. For standard independent Gaussian $G$ on its range,
$$
 E e^{\gamma\|PZ\|^2}
 = E_G E e^{\sqrt{2\gamma}\langle G,Z\rangle}
 \le E_G e^{2Cp\gamma\|G\|^2}\le e^{C'k}
$$
at fixed small $\gamma>0$. Count the finitely many coordinates.
The cost $M/b^4=O(M/L)$ is smaller than $M\rho^2$ at large $\beta$.

There are two more tests of the same strength. Set $\tau=L^{-1/4}$.
The sitewise probability of $\sigma_{\min}(X_x)\le2\tau$ is at most
$C\tau^4=C/L$ by the conditional four-dimensional row projection
of W/planes §3. Formula (3) bounds the log moment of the sum of these
indicators at fixed small positive tilt by $CM/L$. For
$(|X_x|-C_1\sqrt\ell)_+^2$ it gives the same bound, since the uniform
Gaussian tail makes each log moment at the enlarged tilt $O(1/L)$
for sufficiently large $C_1$. On a good box the actual clover differs
from $X_x$ by at most $C/L$. Outside the indicated small-singular-value
sites the polar error is $O(1/(L\tau))$ by the derivative bound in
W/planes §3 integrated on the segment. Everywhere it is bounded.
The total squared discrepancy on the good interiors is therefore
$O(M\rho^2)$ whenever the count is $O(M\rho^2)$. All assertions use
the tree frames and keep the original polar definition.

## 2. Transfer and the subbox approximation

For clarity, the imported comparison is the **pure open** tile with
the smooth collar divided by its value at identity. Use the same
$L,A_{\rm box}$ and good boxes $\beta E_Q\le A_{\rm box}|Q|$ as in
A/slice chart §§1–2 and W/planes §2. For each bad-box set the
good-box comparison uses relative precision $1-C/L$.
The partition loss, density loss and sum over bad sets together cost
at most $\exp(C_0M\ell/L)$. In applying the Gaussian bounds, extend
the other boxes by independent Gaussians and discard their nonnegative
squared contributions. No subbox crosses a tree box.

The same comparison retains a fixed positive tilt of the sum of
$|Q|+\beta E_Q$ on bad boxes, using the exponential bad-box factor of
A/slice chart §2. The sum of $|Y|^2$ over omitted sites with internal
clovers also admits a fixed positive tilt at log cost $O(M\ell/L)$.
Indeed there are $O(M/L)$ sites. Split the four leaves by the boxes
containing their faces. Crossing faces can spend half their action,
bad boxes use the preceding tilt, and the list of good internal face
coordinates has bounded Gaussian covariance plus $O(1/L)$ per entry.
Each face occurs a bounded number of times. This is precisely the
omission argument of W/planes §2. Omissions refer to **original**
box boundaries only. The total energy test $\beta E_T\le CM$ follows
with failure $e^{-cM}$ by the half-action tilt of A/slice chart §2.

Apply Markov at a sufficiently large **constant multiple** of
$M\rho^2$ in every preceding squared or counting test, so the negative
exponent exceeds the comparison cost $C_0M\rho^2$. We obtain except
on pure probability $\le e^{-c M\rho^2}$ all of the following.
The squared column mass on bad boxes and omitted sites is $O(M\rho^2)$,
as is the squared length excess above $C_2\sqrt\ell$ on good interiors.
For each column $h$ on the good interiors, padded by zero elsewhere
in the tree frames, $\|Ph\|^2\le CM\rho^2$. The last assertion follows
from the Gaussian mean test and the discrepancy estimate by contraction.
All array estimates concern internal clovers. No clover across the tile
boundary is required on the chosen support.

To obtain (1), take the double-wrap representative with cuts outside
the lift. F/pressure (3), (5) and its §1 clipped second moment give
$$
 \frac{G_B\int C(u)^2d\mu_B}{z_h^2}\le e^{CVs_0},\qquad
 \frac{\int C(u)d\mu_B}{z_h}\le e^{CVs_0},\quad
 s_0=\ell^{33}\beta^{-3/2}.                                         \tag{4}
$$
Indeed compare numerator moments to untwisted ones by (5), use the
untwisted bounds with $R_0=Z_{0,0}/G_0$, and use (3) on $G_B,z_h$.
Here $\beta N^3=o(Vs_0)$. The pure marginal domination by
$e^{CVs_0}$ times the open law is F/sources §1, from dropping crossing
weights and the reflected untwisted boundary bins. Cauchy–Schwarz works
since $M\asymp_d V$ and $s_0=o(\rho^2)$. We may append the original
F exceptional set, since $\beta^{-1/15}\gg\rho^2$, and the additional
global energy exception $\beta E> C V$ for the sum $E$ of all corrected
deficits. For the latter, cover the torus by finitely many translated
tile interiors at fixed $d$, relocating the cuts for each test by
link signs. Apply the same pure energy and clipped transfer. This
proves (1) with all the exclusions. In particular $c_h\le u^{-h}C(u)$
allows the same negligible exceptional mass in the leading law.

## 3. Original spectral projection

Pair $v(g)$ with a unit $\psi=\Pi_t\psi$. Apply the cutoff of F (21)
which rises from zero at sites with local $W>t^2$ to one in
$\lceil1/t\rceil$ steps. Here $W$ is thirty times the local maximum
adjoint chord in A/low count. The exponential stencil estimate of
A/regulator §1 bounds the commutator with $D$ by $Ct$ by summing a
distance factor in rows and columns. Thus for the cut vector $\phi$,
the form bound A/low count (3) gives
$\sum_\mu\|(1-T_\mu)\phi\|^2\le Ct^2$. All four seam signs and
corrected face chords obey the same proof.

The number of attenuated support sites is at most $CM/(\beta t^8)$.
Indeed a center of attenuation has a nearby face of deficit at least
$c t^4$ and the enlargement costs $O(t^{-4})$ sites per face. The
margin absorbs the enlargement. The clamped row loses at most
$C A\sqrt{\ell}/(\sqrt\beta t^4)\le C A\rho$ in this replacement,
using $a^2\sqrt M=O(1)$. Restoring the excess, bad boxes and omissions
costs $CA\rho$ by §2. The full row norm is at most $CA$ by energy and
the polar bound.

In each good original tree frame the link deviation is
$O(L^{5/2}/\sqrt\beta)$ by A/slice chart (3). Ordinary Poincaré on the
subboxes thus bounds the total counting norm of $\phi-P\phi$ there by
$$
 C b(t+L^{5/2}/\sqrt\beta)\le C\rho .
$$
The ordinary grid estimate follows by telescoping each coordinate
difference along at most $2b$ steps and averaging over endpoints.
Freeze $g$ separately in each subbox, at cost $CJ$ by the row norm
bound. Pair against $P\phi$ and use $\|Ph\|\le C\sqrt M\rho$ for
each good-interior column. This yields (2), even when the profile
varies discontinuously between subboxes. The argument applies to
the conjugated row entering the skew coordinates since the columns
are real and the profile class is conjugation stable.
