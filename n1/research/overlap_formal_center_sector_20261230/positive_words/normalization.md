# A common target with polynomial loss at every sufficiently fine cutoff

Assume H0–H1 in [transfer](transfer.md) and use the unmarked comparison
(T1). This note concerns $b\in{\cal G}$, including nontrivial external
classes, with $h=0$. Write $V_s=n_s^4$, $i=\log_3 d$ and $J$ for depth.
Use the disk parameter $\beta_0=x+R_x z$,
$R_x=x/[8(1+\log x)^{30}]$ in the **untwisted** AP fit A. Define
$$
 D^B_{i,J}(z)=e^{-u_0^A(i,J,z)}
     Z_{B,0}\big(\beta_{\rm bare}^A(i,J,z)\big).
$$
Here $Z_{B,0}=z_0$ for these classes. All collars are identical. The
subscript on $u$ denotes the resolution, including every removed factor.
This function is holomorphic for $|z|<1$, by the A fit and the finite
integral with $z$ entering the common bare coupling. For real $z$ it
is nonnegative. The size estimate from (T1) and division_small (1) gives
$$
 |D^B_{i,J}(z)|\le e^{M V_0}.                                       \tag{N1}
$$
Indeed use the absolute link action, graph and scalar bounds per root
$C_{L,h_*}(1+x)$ with letter weight $h_*$. Bound the regular exponential
by the exponential of the sum of the anchor costs, using exterior
slots of norm at most one. Ignore incompatibilities in the exceptional
packing and exponentiate the hit sum. Haar and unused tags have mass
one. This argument applies also to the seven other rank-two classes.
It neither bounds a reciprocal nor treats exceptional terms as a
positive measure.

## First periods

For $0\le i< k_0$, $n=n_0 d\le C'_L b_0$, apply the relative argument
of division_small §§2–3 with the meshes of [transfer §1](transfer.md).
At the flat identity of the cover every color has $|p|\ge\pi/n$.
The compression of the free terminal band projection onto plus has
eigenvalues $\ge c|p|^2$ by occupied_bands (2)–(5). Thus the plus
map from the range has least singular value $\ge c'/n$. Its graph
over plus has lower block of norm $\le C/|p|$ on mode $p$. On a
unit site slot both squared column and row norms are bounded by
$$
 C n^{-4}\sum_{p}|p|^{-2}\le C'
$$
since a dyadic shell $r\le|p|<2r$ has at most $C(nr)^4$ modes.
There is no lower bound on each individual momentum component needed.

Use the neighborhood of chord $<x^{-1}$ on **each independent cover
link**. Its copies remain in the same neighborhood by conjugation.
All tests are good. The projection changes by $O_L(x^{-1})$, so
transporting its free range by the new projection gives least singular
value $\ge c'/(2n)$ and changes the graph in norm by $O_L(n^2/x)$,
by the inverse difference identity. The rank is constant. The paired
basis fixes the overlap with the plus bra to be positive and at least
$(c'/(2n))^{6 V_0}$. Conjugate the excitations by the exterior of one
plus the graph extended by zero on minus. The slot bounds just given,
and the absolute projection row and column sums of H1, keep their
norms within the fixed letter weight as in division_small (3).
The stationary displacement has absolute sum $O_L(V_0/x)$, using
its curvature factor and the weak derivative estimate. Any additional
exponential image error of H1 fits in this allowance. No flag survives.
Thus the relative error in the paired non-scalar factor is at most
$$
 \exp\{V_0(w_0/500+C_{L,h_*}/x)\}-1 \le 1/2 .
$$
This uses $V_0=O_L((\log x)^8)$ in these first periods. The remaining
real scalar factors have product at least $e^{-M'V_0}$ there by the
absolute action estimate. The **full marginal** at held links after
tag integration is nonnegative also elsewhere. It integrates the
original nonnegative empty coefficient and collar against the
normalized nonnegative gauge likelihoods, since the unmarked plus
pairing is unchanged. Consequently the Haar mass bound on the chord
ball gives, for real $|z|\le1/8$,
$$
 D^B_{i,J}(z)\ \ge\
 \tfrac12 e^{-M' V_0}(c_1x^{-3})^{4 V_0}(c'/(2n))^{6 V_0}
 \ \ge\ e^{-A_0 V_0}.                                              \tag{N2}
$$
This gives no lower bound in a large box by simply repeating the
neighborhood construction.

## Increasing the period with the unmodified fit

The two descriptions $(i,J)$ and $(i-k_0,J+1)$ for $i\ge k_0$
have the same dimensionless microscopic torus, cuts and gauge
integrand at equal bare coupling. For real $|y|\le1/8$ in the second
description, division_periods §§1–2 for **A** supplies real $|t|\le1/4$
in the first, with exactly equal bare coupling and
$|u_0^A(i,J,t)-u_0^A(i-k_0,J+1,y)|\le\eta V_0$.
This is where using the calibrated A numbers in both integrals matters.
The two unnormalized external integrals then coincide directly. Hence
$$
 D^B_{i,J}(t)\ge e^{-\eta V_0}D^B_{i-k_0,J+1}(y).
$$
Take $\theta=1-\log4/\log7>L^{-4}$ and choose $A_0'\ge A_0$
with $\theta(M+A_0')>M+\eta+A_0'/L^4$. If the maximum on
$[-1/8,1/8]$ were below $e^{-A_0' V_0}$, apply three lines to
$D^B_{i,J}((e^\zeta+e^{-\zeta})/16)$ for $0\le\Re\zeta\le\log 7$.
The left edge is the smaller interval, and the image of the strip
is inside the unit disk. Real $|t|\le1/4$ occur for
$\Re\zeta\le\log4$, with modulus bound
$e^{[M-\theta(M+A_0')]V_0}$. Use a maximizing $y$ for the smaller
period whose volume is $V_0/L^4$. The last two bounds contradict
one another by induction starting with (N2). Thus at **every** depth
$$
 \max_{y\in[-1/8,1/8]}D^B_{i,J}(y)\ge e^{-A_0' V_0}.                \tag{N3}
$$
No common maximizing point is asserted.

## Finite-depth small values, then selection

Apply the disk argument of division_target §1 to the actual function
at each depth, centered at a maximizer $y_J$ from (N3).
For each zero $a'$ in $|a'-y_J|\le1/2$, with multiplicity, divide out
$$
  B_{a'}(z)=
  \frac{r(z-a')}{r^2-\overline{(a'-y_J)}(z-y_J)},\qquad r=3/4.
$$
The remaining function $F$ has modulus $\le e^{MV_0}$ on this
radius-$r$ disk. At $y_J$ the factors have modulus $\le2/3$, so
their count is at most $m_d=\lceil(M+A_0')V_0/\log(3/2)\rceil$.
On the disk $|z-y_J|<1/2$,
$M V_0-\log|F|$ is nonnegative harmonic. At $|z-y_J|\le1/4$
its value is at most $3(M+A_0')V_0$ by Harnack. Each factor at real
$0<t<1/8$ has modulus at least $|t-\Re a'|/2$.

Fix any $\delta>0$. Exclude intervals of radius $J^{-1-\delta}$
about the real parts of these zeros. Their total lengths are summable
over $J$ for fixed $d$. By the first Borel–Cantelli lemma and countable
intersection over periods and classes, for almost every **one common**
$t\in(0,1/8)$ and all sufficiently large $J$ at each fixed $d$,
$$
 D^B_{i,J}(t)\ \ge\
 e^{-3(M+A_0')V_0}\big(2J^{1+\delta}\big)^{-m_d}.                  \tag{N4}
$$
One may intersect over positive rational $\delta$ as well.
This finite-depth statement is useful since $J\asymp\beta$ on the
actual fit. It costs a polynomial in $\beta$ with side-dependent
exponent. It is not an exponential in the number of microscopic sites.

For a second version, extract a common subsequence of any given depth
sequence by compactness on $|z|\le9/10$, simultaneously for countably
many $i$ and finitely many $b\in{\cal G}$. The limits are holomorphic
in the interior and each obeys (N3). Delete their countable sets of
real zeros. At each remaining $t$ and fixed $i$, the lower bound is
then a **fixed positive constant** for all sufficiently large depths
of that subsequence. These choices can be made with the usual A
selection, by intersecting full-measure target sets after extraction. This
includes the countable exclusions of A/overlap_antiperiodic_ward_dec25.md
274–303 for the specified family. Fix $t$ once after the intersection.
In particular integrating the log deficits for the limits uses
$\int_0^{1/8}\log(2/|t-\Re a'|)\,dt\le4$ per factor and the same
Harnack bound. The sum over the finite set of classes, divided by
$V_0$, has bounded integral uniformly in $i$. Fatou gives bounded
summed deficits on a common period subsequence at almost every
$t$, if that part of the A selection is needed.

Both conclusions use the same bare prescription as F/sources.
Neither chooses a separate displacement for different external fields.
A previously specified target outside these good sets is not covered
by selection alone. For an already fixed target one can retain
the actual $1/D^B_{i,J}(t)$ in the estimate, or verify the needed
deficit independently. No volume conclusion about sector weights
is used or deduced.
