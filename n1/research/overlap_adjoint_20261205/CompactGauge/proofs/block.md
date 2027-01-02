# Time words and exact changes of scale

## Reflected words

Use the [compact measure](finite.md) at fixed spacing and time period,
with physical external field one. Write a test as a finite sum of ordered
words $L\prod_j(f_j\lambda)$, with bounded link-dependent multipliers $L$
and rows $f_j$. Gauge averaging is on the **product**. For $0<\mu\le1$
use the infimum over decompositions of the sum of the costs

$$
 \|L\|_\infty\prod_j \mu^{-1/2}\sup_U\|f_j(U)\|_2 .
$$

This defines $\|P\|_\mu$ for a test $P$. Every scaled exterior coefficient
is bounded by this cost by the row Gram determinant. Concatenation is
submultiplicative. Write $\omega_m$ for division of the whole integral by
$Z_m$. For $m\ge\mu$, a list of $2k$ rows has conditional moment

$$
 \operatorname{Pf}(-F M_m^{-1}F^T),\qquad
 |\operatorname{Pf}(-F M_m^{-1}F^T)|
 \le\mu^{-k}\prod_j\|f_j\|_2.
$$

Indeed dependent rows give zero. Otherwise write $F=L_0 R$ in an
orthonormal row basis $R$. The compressed matrix has norm at most
$\mu^{-1}$ and $|\det L_0|$ is bounded by the row product. Square the
compressed Pfaffian to conclude. Odd moments vanish. Integrating against
the positive vacuum measure proves $|\omega_m(P)|\le\|P\|_\mu$, with no
spatial volume factor. This includes every fixed bounded cylinder in
$4d$ spin-color entries per site. At zero mass use the original minors.
Their Euclidean coefficient norm is at most $2^{n/2}$, so the same
inequality with factor $2^{n/2}/z$ holds on that box, with $z=Z_0/Z_1$.
Only the positive interval is used for the uniform estimate here.
Each physical point costs a further $1/(\sqrt2 a^{3/2})$.
A sampled test with measure $a^4$ costs
$\sqrt{a/2}\,(a^4\sum_{\substack{x\in\Lambda\\\mathrm{sites}}}
 \|f(ax)\|^2)^{1/2}$ in row norm, where $\Lambda$ is the site set.

Lift rows antiperiodically and links periodically. Time translation
$\tau_s$ translates the links and the signed rows. Let $r$ be the
permutation with seam signs for reflection of time $t\mapsto1-t$.
Reflect spatial links there and temporal links by
$U_4^\theta(\mathbf x,t)=U_4(\mathbf x,-t)^{-1}$. Use the antilinear
reversal $\Theta$ given by conjugating the reflected coefficients and
acting on the field by $S=C\gamma_4r$. The spin factor is real symmetric
with eigenvalues $+1,+1,-1,-1$. Therefore $\Theta^2=1$,
$\Theta\tau_s=\tau_{-s}\Theta$, and both maps are isometric.
Translation by a time period gives the parity sign. Directly,

$$
 X(U^\theta)=\gamma_4r X(U)^*r\gamma_4,\quad
 D_m(U^\theta)=\gamma_4rD_m(U)^*r\gamma_4,\quad
 M_m(U^\theta)=-S^T\overline{M_m(U)}S .
$$

The second equality follows by the unitary covariance of the polar factor
and its compatibility with adjoints. The last uses
$\bar D_m C=C D_m^*$ and $C\gamma_4=-\gamma_4 C$.
The minus is canceled by reversing two generators. The top-order reversal,
signed site permutations and $S$ all have determinant sign one since
$4d$ is divisible by four. Inversion invariance of the gauge law gives
$\omega_m(\Theta P)=\overline{\omega_m(P)}$ even on the massless
polynomial. Thus the pairing $\omega_m((\Theta P)Q)$ is Hermitian.
For time tests $h$ summing translates of any ordered product, the norm
bound is $\|h\|_1\prod_j\|P_j\|_\mu$. The negative part of the diagonal
pairing on the positive-time algebra costs at most $\delta\|P\|_\mu^2$,
where $\delta$ is its supremum on the unit ball, at most one for
$m\ge\mu$. This estimate alone supplies no decay of $\delta$.

## Contact conversion and common approximants

On ordered exterior words apply the map $T$ that contracts any disjoint
subset of pairs, with factor $-f_i C^{-1} f_j^T$ for $i<j$ and the
permutation sign moving the selected pairs to the front. Leave unpaired
rows in their given order. Equivalently it is the exponential of the
pair operator with ordered left derivatives $\partial_j\partial_i$ in
coordinate slots. The factorial cancels the orderings of the even pairs.
The inverse changes the pair sign. This is the word version of moving
the contact exponential between the tagged functional and its tests.
In particular for raw tests the representation and multiplication are

$$
 P\mapsto TP,\quad A\star B=T((T^{-1}A)(T^{-1}B)),\quad
 A^*=T\Theta T^{-1}A,\quad
 \|A\|=\|T^{-1}A\|_\mu,\quad
 A\mapsto\omega_m(T^{-1}A).
$$

The identity $SC^{-1}S^T=-\overline{C^{-1}}$ and reversal show
$T\Theta=\Theta T$. These formulas give exact adjoints, associativity,
the full graded ordering, every equal-time pairing and no change of the
reflected form. In particular the product of two represented linear
fields includes its contraction. Invertibility before integration retains
all saturated terms.

Use the same cylinders, ordered paths and differences with the spatial
seams outside their support. Moving a seam is a signed spin-line frame
change of determinant one. Include finite products of rows dressed by
$D,D^*$ and fixed link derivatives, and sums with summable tails in the
stated norm. The range $2k+1$ truncation of [Sign and locality](finite.md)
costs at most $t^{k+1}/2$ in operator error for $D$. Marked truncations
there have polynomial times geometric tails. Truncated paths use actual
links, agree on every sufficiently large box, and contacts stay in the
union of the supports. Telescope the row products. With $P_k,Q_k$ the
approximants, the normalized reflected error for $m\ge\mu$ is bounded by

$$
 \|P-P_k\|_\mu\|Q\|_\mu+\|P_k\|_\mu\|Q-Q_k\|_\mu .
$$

The negative part obeys the same diagonal bound by Lipschitz continuity.
Time tests and conversion cost the preceding product and isometry bounds.
This is spatial approximation at fixed spacing. It makes no locality
assertion for an arbitrary nonlocal multiplier.

## Ordered links and centered paths

Take $j$ ternary steps with even final extents at least two. A root link
is $U_1U_2U_3$ on a disjoint triple. Solving for $U_3$ gives probability
Haar on the root links and on $4\cdot81-4=320$ free links per coarse
cell. This is left translation also in the disconnected case. The full
folded product stays inside the fiber. No second collar cuts the coarse
image.

On the sites $3X+\{0,1,2\}^4$ transport from the root $3X$ to the
central site in increasing axis order, then out to each site in increasing
axis order with the required signs. The ordered matrix transports the
field **back** to the root. This change from corner paths costs at most
eight edges and reduces the transverse strip estimate in
[the gap calculation](lift.md). Use the real adjoint transports divided
by nine in the averaging matrix $Q$. The 81 sites per cell give

$$
 QQ^T=1,\qquad Q C^{-1}Q^T=C_c^{-1},\qquad
 Q\,\mathrm{chir}=\mathrm{chir}_c Q,\qquad T_3=Q/\sqrt3.
$$

Here a subscript $c$ denotes the corresponding array at the coarse sites.
The factor is forced by $3^{3/2}/81=1/(9\sqrt3)$ for the arithmetic
mean of the physical field. The paths intertwine all site transformations.
Cells have no internal seam, and winding paths keep the assigned spin
sign. For $n_c=n/81$ and coarse column $\chi$, insert

$$
 K_3=3^{-n_c/2}
 \exp\{\tfrac32(\chi-T_3\lambda)^TC_c(\chi-T_3\lambda)\}.
$$

The integral in $\chi$ is one by translation and the even final box.
The ordered noise covariance is $-C_c^{-1}/3$. For any spectator $O$
integrate $K_3\,G_\beta\exp(\lambda^TM_m\lambda/2)O$ over $\lambda$ and
the free links. Denote this density by $\rho_3[O]$. Integrating the
remaining variables gives the original undivided coefficient, by compact
Fubini and the even dimensions of the Berezin integrals. This works for
all original tags including vanishing source-free strata.

## Retained scales and the derivative sign

Apply each integral to the complete preceding density. For $b=3^j$
write $Q_b$ for the successive product of means without dilation
($Q_1=1$), $T_b=Q_b/\sqrt b$ and $n_b=n/b^4$. Products on the root
lines have $b$ links, and the free Haar coordinates are inverted in
reverse depth order. The noise coefficient satisfies
$c_1=0$, $c_{3b}=(1+c_b)/3$, hence $c_b=(1-1/b)/2$. For $b>1$,

$$
 K_b=c_b^{n_b/2}
 \exp\{(\chi_b-T_b\lambda)^TC_b(\chi_b-T_b\lambda)/(2c_b)\}.
$$

For earlier or later scales $b,b'$ the cross covariance is

$$
 N_{bb'}=-c_{\min(b,b')}\sqrt{\frac{\min(b,b')}{\max(b,b')}}\,
                  C_b^{-1}Q_b Q_{b'}^T .
$$

For the earlier field propagate its noise by the remaining mean. For
reverse order use the negative transpose. This proves the single and
joint kernel identities by testing the exponential of left sources
$\xi_b^T\chi_b$, since complementary monomials separate coefficients.
At fixed links, for the original polynomial $P_m$ the output is

$$
 J(\xi)P_m(A\xi),\quad A\xi=\sum_{\substack{b\\\mathrm{retained\ scales}}}T_b^T\xi_b,\quad
 J(\xi)=\exp\left(-\tfrac12
 \sum_{\substack{b,b'\\\mathrm{retained\ scales}}}\xi_b^TN_{bb'}\xi_{b'}\right).
$$

Include $b=1$ for arbitrary fine spectators. Removing $J$ and multiplying
by $\exp(-(A\xi)^TC^{-1}A\xi/2)$ gives exactly the subtracted fine
polynomial of [the axial identity](index.md). All factors stay inside
the fiber and are inverted for raw moments. Rotation by the common angle
on a component orbit intertwines each transport, including those that
exchange factors. More generally a fixed component system uses its
parallel orbit projections. Sum the termwise phases with the original
weights. None of these operations replaces an interacting output by a
Gaussian.

For the terminal density $\rho_b$ and $\chi_b$-independent $O$, vary the
original field by $\mathcal V\lambda=S\lambda$ with
$S=\mathrm{chir}(1-D)$. With a **left** derivative the exact law is

$$
 \rho_b[\mathcal V O+
 (m\lambda^TC(1-D)\mathrm{chir}(1-D)\lambda-\nu)O]
   =-\partial_{\chi_b}\cdot\rho_b[(T_b S\lambda)O].
$$

Indeed for the odd column $u=T_b S\lambda$,
$\mathcal V K_b=-u\cdot\partial_{\chi_b}K_b
=\partial_{\chi_b}\cdot(uK_b)$.
The left side plus the integral of $(\mathcal V K_b)O$ vanishes.
Thus a plus on the right with that derivative order would be wrong.
For instance on two zero modes take $K=(\chi_1-\lambda_1)
(\chi_2-\lambda_2)$, $S=1$ and $O=1$. The density is one, the
transported first moments are $\chi_1,\chi_2$ and the left side is
$-2$. This corrects the left-derivative sign in the SU(3) comparison
submission, block §3. Coarse spectators follow by integration by parts
or the joint tag formula.

## A norm on the full image

At fixed links give a row $f\lambda+s\eta$ containing tags $\eta_i$
cost $h\|f\|_2+\sum_{\substack{i\\\mathrm{tags}}}r_i|s_i|$
for positive radii $h,r_i$. Take the projective exterior norm as in
Reflected words in every degree, then sum the degrees and take the
supremum over the **whole** gauge domain, extending the weighted input
by zero. Hadamard and concatenation prove definiteness and product
constant one. A normalized Gaussian noise $\zeta$ of ordered covariance
norm at most $M$ satisfies

$$
 \|\mathbb E F(B\chi+\zeta,\eta)\|_{h',r}
       \le\|F\|_{\|B\|h'+\sqrt M,r}.
$$

Expand each row into mean, noise and tags. For every noise subset the
row compression bound above pays $\sqrt M$ per contracted slot, hence
the product of the three costs sums all choices without a factorial.

Extract the reference measure $2^{-n/2}d\lambda\,
e^{\lambda^TC\lambda}$ of covariance $-C^{-1}/2$.
The new covariance is $-(c_b+1/(2b))C_b^{-1}=-C_b^{-1}/2$.
The cross term is $-C^{-1}T_b^T/2$. Subtract $T_b^T\chi_b$ from
$\lambda$ to eliminate it. The residual covariance is
$-(1-T_b^TT_b)C^{-1}/2$. Joint source exponentials factor, proving
the conditional formula even with a singular physical operator.
Since $2/\sqrt b+1/\sqrt2<2$ for $b\ge3$, the relative density map
contracts at $h=h'=2$. Integrating the free links is a probability
average. Each retained mean row has weight $b^{-1/2}$ and the physical
rescaling uses $ba$ in the point and test costs above.

With $W_{\max}=\max_G W>0$, $K_m=(|m-3|+|1-m|)/2$, the microscopic
relative density is $2^{n/2}G_\beta$ times the exponential of
$\lambda^TC(D_m-2)\lambda/2$ plus the tagged linear couplings.
Its norm at two is bounded by

$$
 2^{n/2} W_{\max}^{6V}
 \exp\left(2n K_m+2\sum_{\substack{i\\\mathrm{tags}}}r_i\sup_U\|f_i\|_2\right).
$$

Use the singular vector decomposition of the quadratic form, its
trace norm at most $nK_m$, and the exponential series. All degrees
are kept. An extensive exponent costs $b^4$ times as much per new
site. This estimate controls exact operations only.
