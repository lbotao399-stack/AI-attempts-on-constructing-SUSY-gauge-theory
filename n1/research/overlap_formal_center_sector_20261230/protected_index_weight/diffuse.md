# Protected weight outside small index-changing repairs

Use the true gauge law, conventions and input aliases of [README](README.md).
Fix one of the 64 labels, $r=h+2$ and either chirality $\chi=\pm1$.
Write $Z_\chi(T)=\int_T\mathbf1_{\nu=2\chi r}H_r\,d\mu_B$.
Only $s=r$ contributes. Put $\ell=1+\log\beta$, $V=N^4$,
$M=V\beta^{-3-1/100000}$ and $\lambda=a\rho^2$.
All comparisons below are at the **same** original $\beta$.
The smooth index, spectral and pressure inputs are specified below.

There are compact gauge-invariant neighborhoods $\mathcal T_\chi$
of a smooth protected orbit, with radius $C\sqrt{\ell/\beta}$
in maximum fundamental link chord modulo site rotations, for which
$$
 \boxed{\quad e^{-o(M)}
 \ \le\ \lambda^r Z_\chi(\mathcal T_\chi)/z_h
 \ \le\ \lambda^r Z_\chi(\text{all})/z_h
 \ \le\ e^{o(M)}.\quad}                                             \tag{F1}
$$
Here $o(M)$ in each cost is nonnegative and can be chosen uniform
in the finite set of fluxes and signs. Both end bounds are logarithmic.
In particular the lower bound is much smaller than any fixed power
if one uses the error allowances of the proof.

For a set $S$ of links let $\mathcal R(S)$ be the collection of
incident four-cubes and let $\partial_p S$ be the elementary
plaquettes containing both a link of $S$ and a link outside $S$.
For **every** $U\in\mathcal T_\chi$, every $S$ and every admitted
minimal-index $Y$ agreeing with $U$ outside $S$, write
$q=|\nu(U)-\nu(Y)|/4\in\{1,2\}$. There are constants independent
of $U,S,Y$ such that
$$
 \sqrt{E_{\mathcal R(S)}(Y)}
 \ \ge\
 \sqrt{\big[c_* q-C|S|/V\big]_+}
     -C\sqrt{|\partial_p S|\ell/\beta}-C\sqrt{|S|/V}.               \tag{F2}
$$
Here one can use $c_*=2\pi^2/(1+5\cdot0.0084)$ by [geometry](geometry.md).
If the proposed filling has $E_{\mathcal R(S)}(Y)=o(1)$,
the same argument uses $2\pi^2-o(1)$ in place of $c_*$.
All deficits and cell charges are for corrected plaquettes.

It follows that even after excluding **all** low-energy minimal
fillings on masks with $|S|=o(V)$ and
$|\partial_p S|=o(\beta/\ell)$, the protected numerator has
the lower bound in (F1). The statement is simultaneous for any
chosen upper envelopes of those orders. It applies to arbitrary
$|S|=o(\beta/\ell)$, and to full interior box masks with side
$o((\beta/\ell)^{1/3})$, hence up to $o((\beta/\ell)^{4/3})$
links in these boxes. The latter follows since only a fixed-width
boundary layer contributes mixed faces. On smaller arbitrary masks
$|S|=o(\beta/\ell)$ we also have $E_{\mathcal R(S)}(U)=o(1)$,
so **replacing the protected filling by a minimal one** increases
the Wilson deficit by at least $c_*q-o(1)$. This last sign need not
hold for large boxes. It is a comparison of action, without any
claim on Jacobians, collar factors or determinants.

For the stronger exclusion at the critical boundary size and a
sharp example see [boundary](boundary.md) (F6)–(F7).

Thus dropping the unrepairable fields as an exceptional set of
relative weight $\le e^{-cM}$, $c>0$ fixed, would fail on this
actual law. The same obstruction holds in the probability normalized
by $Z_\chi(\text{all})$. The estimates permit boundedness, growth,
or smaller-scale suppression of the requested ratio.

## 1. The protected anchor has the required spectral data

Use the double-wrap representative. By P/degree (3) at $k=1$
and the smooth comparisons in F/anchors (2),
there is a fixed smooth reference $Q$ in link frames such that
$$
 \begin{gathered}
 \nu(Q)=2\chi r,\quad \dim_{\mathbb C}\ker D(Q)=2r,\qquad
 \#\{j>2r:\sigma_j^{\mathbb C}(D(Q))\le t\}\le CVt^4,\\
 \|Q_e-1\|\le C/N\quad\text{off wraps},\qquad
 \|1-(-1)^{B_p}Q_p\|\le C/N^2 .
 \end{gathered}                                                       \tag{F3}
$$
The count here is in **complex** slots. For $b\ne0$ use the integral
Cartan lift with Pfaffian of magnitude $r$ in P/degree, obtained by
changing a complementary entry by an even integer. For $b=0$
use its smooth charge-one clutching construction. A smooth frame
on the pullback to the closed fundamental cube exists by
contractibility, with bounded connection and transition matrices.
It gives the stated nonwrap and face estimates also for this seed.
An axis reflection changes the grading sign and preserves the four
spin characters. Equivalently reflect the smooth bundle before
sampling, using the ordinary index theorem with the reversed
orientation. The binary periods are unchanged, and frames can be
chosen afresh on the cube. In the Cartan case either integer sign
is available directly in F/anchors' link formula.

The exact nullity and the gap $c/N$ *at the anchor* use the fixed
smooth bridge and compactness on the orthogonal complement as in
P/degree lines 196–263. The covariant difference form on the
singular subspace through $t$ costs $C(t^2+N^{-2})$ by the same
plaquette defect bound as F/anchors lines 212–219. The diagonal
heat bound there and min–max give $CV(t^2+N^{-2})^2$ slots,
and removing the $2r$ null slots gives (F3) using $t\ge c/N$
whenever the remaining count is positive. No such gap is asserted
in the neighborhood. Take $\mathcal T_\chi$ to be the image of
the closed product ball about $Q$ under all site rotations,
enlarging its fixed radius constant once below. Every member has
positive gauge density and the same exact index eventually by
telescoping chords and the Wilson gap along short radial paths.

## 2. The pressure comparison retains this entire index

Apply R/pressure (P1)–(P9) at zero mass only. We spell out
the change in the determinant quotient, since the global
minimal coefficient is **zero** on the desired set. Denote
the untwisted auxiliary comparison integral in R by $\mathcal M_0$,
the constant clip by $C_0(t)$, the flow height by $s_*$,
$b_*=s_*/4$ and the frame length by $R_0\asymp\beta/\ell^2$.
Write $u=1/(8R_0)$, $S_0=N^3$ and $D_*=1+R_0 S_0+V/R_0^4$.
Then
$$
 e^{-o(M)}\mathcal M_0\le b_*^h z_h
     \le\int C_0(b_*)\,d\mu_B\le e^{o(M)}\mathcal M_0.
$$
The upper bound for $b_*^r Z_\chi(\text{all})$ is immediate from
the **same** last clip. On the R/pressure good event $\mathcal G$
in the comparison integral, use the simultaneous holomorphic
paths of (P5) with the new $Q$ in the four-AP numerator. The
original framed nonwrap logarithms and the independent wrap
redraws have norms at most $C\sqrt{\ell/\beta}$. The real
image for $0\le z\le1$ therefore lies in $\mathcal T_\chi$.
On the disk of radius four the trace norm comparison $CS_0$
is unchanged by (F3), as only the wraps and seams can cost
order one per bond.

In R's notation let $K(z)$ be the deformed Hermitian-on-real
matrix $\Gamma D$, $L_*(z)$ the same invertible auxiliary thermal
matrix with the free low subspace shift, and $P_0$ the fixed
kernel projection of $K(0)$ of rank $2r$. No modulus or adjoint
of a holomorphically deformed matrix is used in the function
$$
                   f(z)=\frac{\det(K(z)+uP_0)}{\det L_*(z)} .
$$
The two bounds on $\log|f|$ in R (P6) hold with the same
$CD_*$ cost. Indeed $\|uP_0\|_1=2ru$, and at zero the
unlifted positive-slot log loss is at most
$\int_0^u CVt^4\,dt/t$ by (F3). On the real interval the index
is constant by the path from $Q$, giving at least $2r$ null
slots. The rank and kernel argument of (P7) gives exactly
$$
                |\det(K(z)+uP_0)|\le u^{2r}H_r(U'(z))^2 .
$$
At larger nullity both sides vanish. At exact nullity the
kernel projection contributes a determinant of a positive
contraction. The Jensen and Harnack calculation of (P8) therefore
gives, for at least half of $[1-\beta^{-6},1]$ at every input
and redraw,
$$
        u^r H_r(U'(z))\ge e^{-C\ell D_*}C_0(u;U'(z)).
$$
It is essential to test the protected coefficient on this image.
The rank-$2h$ correction of the minimal formula would give an
identically vanishing numerator there.

Apply the full-dimensional pushforward (P9) to
$g=\mathbf1_{\mathcal T_\chi}H_r$. Its small displacement
estimate concerns the nonwrap map near $z=1$ and is unchanged
since $Q_e$ there is $O(1/N)$ from one. Its wrap Haar density
estimate uses the same independent balls. Compare the last
clip to the auxiliary thermal clip at the original input as
in R §4, then use (P4) and (P3). This gives
$$
 b_*^r Z_\chi(\mathcal T_\chi)\ge u^r Z_\chi(\mathcal T_\chi)
       \ge e^{-o(M)}\mathcal M_0 .
$$
The costs $\ell D_*$, $V\beta^{-5}$, $\beta S_0$,
$V\ell s_*^4$, and the depth error in R/depth (D) are all
$o(M)$. Finally $\log(1/\lambda)=O(\log N)=o(M)$.
This proves (F1). This use of R includes its folded thermal
and frame hypotheses. With the older inputs in R the same
proof uses $M_0=V\beta^{-3-2/10^8}$. All auxiliary matrices
are comparison devices and introduce no sea mass.

## 3. Only mixed plaquettes cost the frame error

Undo a site rotation so that $U$ is within
$\epsilon=C\sqrt{\ell/\beta}$ of $Q$ on every link. Use
the same rotation for $Y$. Construct $W$ equal to $Y$ on $S$
and equal to $Q$ off $S$. Thus $\|W-Y\|_\infty\le\epsilon$.
In particular the corrected cap of $W$ is at most $1/120+4\epsilon$,
eventually below $0.0084$, and the short link homotopy from
$Y$ preserves the sign trace by the Wilson gap. This is an
auxiliary path. Its gauge weight need not be positive.
By [geometry](geometry.md) applied to $W,Q$,
$$
 E_{\mathcal R}(W)+E_{\mathcal R}(Q)\ge c_* q,\qquad
 E_{\mathcal R}(Q)\le C|S|/V .
$$
Use Minkowski on the vector of corrected face chords in these
cubes, counting each incidence with squared weight $1/8$.
On all-inside faces the chord of $W$ is that of $Y$.
On all-outside faces it is the anchor chord.
On mixed faces it is at most the chord of $Y$ plus $4\epsilon$.
A face occurs at most four times. Hence
$$
 \sqrt{E_{\mathcal R}(W)}
 \le \sqrt{E_{\mathcal R}(Y)}+\sqrt{E_{\mathcal R}(Q)}
                          +C\epsilon\sqrt{|\partial_p S|}.
$$
This proves (F2). In the low-energy case each affected chord
of $Y$ tends to zero, and off the mask the hybrid uses the
anchor. The local cap in the cubical bound then tends to zero.
The argument is uniform over masks selected after the fields
are known. For comparison, A/diffuse_charged_source_outside_local_fillings
bounds thermal sources with a restriction on the **number** of
changed links by a Gaussian box construction. Here the comparison
uses both chiral signs, all fluxes and the original four-AP deleted
coefficient. Its boundary condition controls dense changed
interiors even when their total starting energy need not vanish.

## 4. The same obstruction is visible on one prescribed physical tile

This step strengthens the scalar statement. Fix any nonempty open
ball compactly inside the prescribed F support, let $I$ be the
lattice sites inside a smaller ball and put
$\delta_I(X)=\sqrt{\det(E_X^\dagger 1_I E_X)}$ on the protected
stratum with $E_X$ a kernel isometry. Use zero at larger nullity.
Then
$$
 \lambda^r z_h^{-1}
 \int_{\mathcal T_\chi} H_r\delta_I\,d\mu_B
                  \ge e^{-o(M)} .                                 \tag{F4}
$$
At the **fixed smooth** anchor the least eigenvalue of
$E_Q^\dagger 1_I E_Q$ is bounded below by a positive constant
eventually. Indeed otherwise choose unit kernel spinors losing
all their mass there. The fixed-smooth compactness argument
for (F3) gives a strongly convergent subsequence with nonzero
continuum limit, harmonic and zero on a smaller open ball.
This contradicts weak unique continuation for the smooth
twisted Dirac operator, the same input as L/detection §1 and
A/chiral_bilinear_separation_law_review line 17.

Let $P_I$ project orthogonally onto the columns of $1_I E_Q$.
It has rank $2r$, $P_I\le1_I$, and
$E_Q^\dagger P_I E_Q=E_Q^\dagger 1_I E_Q$.
In the holomorphic quotient of §2 replace $P_0$ by this **fixed**
$P_I$. The upper bound is unchanged by its rank and norm.
At zero the determinant is multiplied by
$\det(E_Q^\dagger 1_I E_Q)$, hence the lower log changes by
$O(1)$. To check the real comparison, in the eigenbasis of
$K(z)$ at exact nullity the determinant has degree at most
$2r$ in the shift, and all terms below that order vanish.
Its modulus equals
$$
 u^{2r} H_r^2\det(E^\dagger P_I E)
       \le u^{2r} H_r^2\delta_I^2,
$$
where $E$ is the current kernel isometry in the calculation
frame. Site rotations commute with $1_I$. Thus the final
inequality uses only the physical field and is independent
of the frame chosen at the input. Larger nullity gives zero.
Use the pushforward with $\mathbf1_{\mathcal T_\chi}H_r\delta_I$.
This proves (F4).

Apply [visibility](visibility.md) (V2) with this same restricted
positive functional. The balls there fit inside the original
prescribed support. The fixed-dictionary argument there also
works for this functional, since its domain is independent of
the tested profiles. There is a finite, cutoff-independent
dictionary of ordinary polar pairs on **that one chart** whose
largest sign-corrected centered $2r$ response from
$\mathcal T_\chi$ alone is at least
$$
 c_{d,\epsilon}\,
 a^{7r}(1+\log N)^{-2r-\epsilon}
 z_h^{-1}\int_{\mathcal T_\chi} H_r\delta_I\,d\mu_B
                 \ \ge\ e^{-o(M)} .                               \tag{F5}
$$
Constants may depend on the support and refinement sequence.
This is an actual signed physical-row lower estimate, though
only on the indicated logarithmic scale. It also bounds the
whole centered same-chirality response from below because the
centered polynomial on these rows at degree $2r$ requires exactly
these saturated zero modes and has the fixed sign. In the original
ordinary variation the all-zero list has this contribution. For
an upper bound at this scale, the full polar row norms are bounded
at fixed physical side and the paired coefficient on the protected
set costs at most $C_d a^r H_r$ by the kernel formula. Thus the
logarithm of the largest such response divided by $M$ tends to
zero. Polynomial decay is compatible with this result.

## 5. Prescribed, separated pair supports

In (F5) each of the $r$ pairs may even have its own fixed
interior ball $I_i$, allowing mutually disjoint choices in the
one tile. Take $I_i$ to count sites in a strictly smaller concentric
ball so the bumps fit inside the given open support. Here is the modification, including the normalization.
In the same smooth calculation frame put
$$
 G_i=E_Q^\dagger 1_{I_i}E_Q,\qquad
 B_i=1_{I_i}E_Q G_i^{-1} J_i,\qquad B=[B_1,\ldots,B_r],
$$
where $J_i$ includes the $i$-th complex coordinate pair of the
kernel. Use paired orthonormal coordinates. By §4 every $G_i$
has a uniform positive lower bound, so $\|B\|\le C$ and
$E_Q^\dagger B=1$. Use $B B^\dagger$ in place of $P_I$.
Its norm and trace norm are bounded, it has rank $2r$, and
the kernel determinant at the anchor is one. At a real image
the kernel multiplier after taking the square root is
$|\det(B^\dagger E)|$.

Define the nonnegative field function
$$
 m_I=[t_1\cdots t_r]\sqrt{
   \det\left(E^\dagger\left(\sum_i t_i 1_{I_i}\right)E\right)} .
$$
Use the polynomial from the paired Pfaffian expansion for the
square root on the nonnegative orthant. At rank excess put $m_I=0$.
In the stacked copies of the $I_i$ this is the sum of the
nonnegative determinants selecting one complete row pair from
each copy. In each copy the columns of $B_i$ are paired, orthogonal
and of common norm $\le C$. Complete their normalized versions
to a paired orthonormal basis there. The corresponding selected
term now bounds $|\det(B^\dagger E)|$ up to a fixed factor.
Thus the gauge-invariant $m_I$ works in the final pushforward.
With independent signs supported on each separate ball as in
(V2), summing plane choices gives exactly
$(ca^3)^{2r} m_I$. There is no additional factorial when copies
are labelled. The fixed-dictionary argument and (F5) apply.
This is a lower bound for paired profiles with spatially
separated pairs. It does not assert separation of the two
slots *within* a pair or a continuum noncontact limit.
