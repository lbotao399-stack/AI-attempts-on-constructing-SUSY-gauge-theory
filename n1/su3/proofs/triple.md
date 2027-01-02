# A strictly signed chiral triple at one magnetic period

OpenAI Codex, 2027-01-01. Use the first ratio of
[common](common.md) with $x$ sufficiently large before
the choices of selection. Compare [the paired estimate
§§1–5](../../research/mass_gap_20261227/gap_twisted_pair_dec27.md).
Here the odd number of mass vertices requires a
sign. Use $M_+$ of tangent in source order, and
write $B_+=-M_+$, the positive mass derivative.

## 1. Geometry and signs

Take P of magnetic with side $d$ the least power of
three with $n=n_0d\ge x^{1/4} S_x^{-3/8}$.
As $n_0\le3 C_L b_x$, $d\to\infty$ with $x$.
Fix this period once and omit the finite initial
segment of A whose sides are smaller. Put
$n_s=nL^s$, $T_s=n_s/b_{y_s}$. Use the actual A
couplings and waves and **A scalar per site**
on the P volume at each depth, writing $u_0^{A,P}$
for that compensation at the terminal spacing.
For fixed nonnegative smooth profiles $f_i$
on the unit torus specified below, with disjoint supports,
we claim
\[
   c_x\le e^{-u_0^{A,P}}\mathcal Z_P\le C_x,\qquad
   c_{x,f}\le e^{-u_0^{A,P}}\mathcal Z_P(B_+^{\otimes3};f)
                                      \le C_{x,f}                  \tag{1}
\]
with positive finite bounds independent of A side and
depth. Take the unit reference $v$ for $B_+$ of
columns §1, i.e. with raw slots divided by $h^2$.
By columns (2) and tangent (1), insert at site $u$
\[
            a_N^4\,L^{3N} h^{-2}
               (\prod_{s<N}\lambda_s)^{-1} f_i(u/n_N)\, B_+(u).
                                                                    \tag{2}
\]
All multipliers on the raw derivative are positive.
The constant conversion $a_0^{-3}h^2$ per reference
gives the corresponding first physical field.
Use the centered letter contact of occupied (1).

The undivided triple is nonnegative at each microscopic
field. The only contributing mismatch is six empty
plus directions and no filled minus directions.
The selection requires difference six, and every
kernel slot must be saturated. On the paired
six-dimensional space let $E$ be an isometry and
$H_i=E^* f_i E$. The overlap on complementary
paired subspaces is positive and the coefficient
multiplying it, apart from the positive units, is
\[
 \mathcal P(H_1,H_2,H_3)=[s_1s_2s_3]\operatorname{Pf}
                  ((\sum_i s_i H_i)J_6),                           \tag{3}
\]
where $J_6$ has three upper-positive skew pairs.
Indeed $C=-J$ on plus and $-M_+$ is the sum of
ordered paired creations with positive coefficient
since $X_+=J a^\dagger_+$. The projected creation
bivector is $E^* f_i J\bar E=H_i J_6$.
For positive quaternionic Hermitian $H_i$ diagonalize
each separately in orthonormal paired lines. Expand
(3) over one line from each matrix. Each term is
the product of the eigenvalues times the complex
determinant of the concatenated three paired lines.
It is nonnegative by quaternionic polar decomposition,
zero when dependent. If $H_i\ge b_i I$ then
$\mathcal P\ge6 b_1 b_2 b_3$ for $b_i\ge0$
by multilinearity. Nonnegativity persists on each
terminal link marginal with the positive P likelihood
since every auxiliary substitution preserves the
plus bra by occupied §2.

Choose the profiles so that the **continuum**
compressions on the frame $v_*$ of sixmodes §3
are strictly positive definite. Choose a smooth
cutoff inside the open unit cube with compression
$\ge I/2$, by removing sufficiently thin edge strips.
Multiply by each of three nonnegative smooth functions
on a circle of positive integral and disjoint closed
supports, evaluated at $m x_1$ for a large fixed
integer $m$. As $m$ increases each compression
converges to the cutoff compression times the circle
integral by Fourier expansion. Fix such an $m$,
then the separation and profiles, before taking $x$
large. On the patch of sixmodes
\[
        n^{-2}/\tau(x)\le S_x^{-1/4},\qquad
                      n^4 w(x)\le81 S_x^{-1/2}.
\]
Every fixed power of $b_x$ times the first quantity
tends to zero. All terminal tests are strictly good,
including for the radial chart below. The packing
is empty.

## 2. Estimates on actual insertions

Use the lifted comparison of magnetic §2, now
first changing the side and then the seams. Keep
the A parameters including subtraction constants,
allowing nonzero short readings in the small
differences. By the proof of common (2) the rough
propagation factor is $C_L y_s^{C_L}$ including
all preimages, with forcing $C_L y_s^{C_L}e^{-c_L T_s}$
on the original lifted lists. Here $T_0$ grows
faster than any power of $\log x$, $T_{s+1}\ge L T_s/2$,
and $\log(C_L y_s^{C_L})\le c_L T_s/8$ after delay.
Thus
\[
      \sum_{j\ge s} \left(\prod_{l=s}^j C_L y_l^{C_L}\right)
                  e^{-c_L T_j}\le C'_L e^{-c'_L T_s}.             \tag{4}
\]
Keep scalar differences per root before summing
with $n_s^4$. This gives the unmarked bound
$C_L w(y_s)$ and scalar sum $O_L(n^4 e^{-c'T_0})$.
The compensated unmarked norm is at most
$e^{C_L(1+x)n^4}$ by vacuum (1).

The single mark on A costs
$C a_0^4 L^{-.99s}$ per root by columns §3 and
profiles §§1–2, with bounded profile norms since
the physical profiles are $f_i(\cdot/d)$. It has no
scalar by residue two. Apply (4) in the displayed
units to the one-mark differences. Each unmarked
change is already exponentially bounded and each
linear propagation with fixed parameters satisfies
the rough bound by the fixed distinguished root
in columns §2. This gives the same single cost on
P and the additional $C_L e^{-c'T_s}$ on the difference.
Terms containing two or three marks have no
bare joint input. At a first join containing two
different marks the supported list must traverse
at least $c_f n_s/b_s$ cover balls in the step
producing level $s$, by the profile separation.
This holds before extracting a scalar. Use one
reserve on this cover and (4) for the subsequent
steps. At a third mark either use that same
traversal or the previously estimated double
term times one singleton. The product bound of
profiles and induction over these two sizes, with
a smaller exponential rate at each, give total
terminal norm and extracted scalar sum
\[
               \le C_f a_0^{4j} n^4 e^{-c_f' T_0}
               \quad(j=2,3)
\]
for each connected term. A disconnected extra
singleton costs at most $C a_0^4 n^4$. These
bounds also prove the upper estimates in (1).

For the vacuum lower bound use the flat covering
ball of per-link radius $1/x$, where every octet
mode has one shifted component $\ge 2\pi/(3n)$.
The mode sums and inverse comparison of vacuum §2
apply with this lower constant. Indeed
$n^2/x\to0$, $n^4/x\to0$, $n^4 w(x)\to0$.
The stationary displacement costs in total
$C_L n^4(x^{-1}+e^{-c_L n})$, allowing recorded
windings. Thus the relative error tends to zero
on this ball. Its Haar mass and the remaining
positive factors there are bounded below for
fixed $x$, uniformly in depth, and the complementary
integral is nonnegative.

## 3. The nonzero term

Use now the curved patch of sixmodes. In the terminal
singleton keep just the short regular two-slot
part at identity in locally based frames, times
$a_0^4 f_i(o/n)$ at the root. The error in
excitation norm per root is $o_x(1)a_0^4$ uniformly
in depth. Indeed §2 pays the difference of geometry.
In the parent cell the profile minus the root value
has supremum $O(1/n)$ and physical Lipschitz bound
$O(1/d)$, so profiles §1 pays its removal.
For the constant profile the A column is precisely
$a_0^4 U_0^o v$ by columns (2). Long, exceptional
and higher-degree terms tend to zero by the
$r_s$ recursion of tangent §3 with fixed ratio,
since $p_s y_s^{-1/2}\to0$ uniformly and
$r_N=0$. A zero-slot term is forbidden by charge.
In radial frames on the short patch of radius
$C_L b_x$ the chord is $O_L((1+b_x)^2 n^{-2})$
by plaquette exchanges. Scaling the logarithms
to zero stays in the weak chart, even bounding
the face by four link costs. The normalized first
derivative bound therefore pays
$C_L(1+b_x)^2 n^{-2}/\tau(x)=o(1)$. This changes
the formal slot coefficients only.

Remove the common positive gauge and stationary
scalar and divide by $A(U)$ of sixmodes §3.
Its estimate (2) supplies $n^{-12}$ on any
excitation error, cancelling the three full root
counts. Thus all the errors just made cost
$o_x(1)a_0^{12}$ in these units. The same holds
for the joint terms by §2, retaining the actual
supports even on scalar pieces. A scalar times
a word of insufficient charge contributes zero.
For the regular unmarked remainder use
$\exp(C_L n^4 w(x))-1=o(1)$. The factors used
outside have product bounded below by
$e^{-C_L(1+x)n^4}$ after compensation, by the
gauge and stationary bounds of vacuum §1 and (4).

In the surviving six creations, each sampled
column read through $1-H$ differs from $J_n v_*$
in $\ell^2$ by $O_L(1/n)$ and has sup norm
$O_L(n^{-2})$ by sixmodes §3. For a fixed slot
displacement sum its error over roots by
Cauchy–Schwarz at cost $O_L(n)$. Even allowing
all $O_L((1+b_x)^4)$ displacements of this slot,
the five remaining factors $O_L(n^{-10})$ and
two other root sums $n^8$ give $o(1)$ in total.
Smooth transport to the root costs a further
$O_L((1+b_x)n^{-3})$ per slot in the sampled
units, by the local covariant derivative bound,
including the $n^{-4}$ perturbations. All changes
of local colour frames are isometric. Hence the
actual reading reduces to the constant plus
test at each root, which is exactly $P_3$ of
columns §1 undoing its factor $h^2$ per insertion.
There is no factor eight on the open test. The
colour sum is in the compressed matrices in (3).

Writing $H_i^*{}_{\rm cont}=\int v_*^\dagger f_i v_*$
for the smooth compressions, the three Riemann
sums give
\[
       a_0^{12}h^{-6}\left(
       \mathcal P(H_1^*{}_{\rm cont},H_2^*{}_{\rm cont},
                     H_3^*{}_{\rm cont})+o_x(1)\right).
\]
This is strictly positive uniformly for large
fixed $x$. Restoring $A(U)$ costs at worst
$(c/n)^{16 n^4-6}$ as a lower factor. The link
ball of radius $n^{-4}$ has product Haar mass
at least $(c n^{-32})^{4 n^4}$ in eight dimensions.
Integrate there and use §1 for the complement.
This proves (1) at the original couplings. No
assertion of a nonzero ratio as $x\to\infty$ is
needed.
