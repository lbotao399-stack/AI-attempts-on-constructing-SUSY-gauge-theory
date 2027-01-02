# An orbit mass reading with an absolute physical denominator

## Which response is measured

Use the real scalar coefficient of the explicit breaking in the
[original axial law](index.md). The integrated insertion on an orbit
is $m\lambda^TC(1-D)\mathrm{chir}(1-D)\lambda$, with the anomaly
and the variation of the source kept separately. The same scalar
occurs as $2mG\cdot\lambda$ in the [bare current identity](ward.md).
A separated current determinant that assumes the absence of index
two is unsuitable for all global forms. For example the two unit
complementary periods of $PSU(3)$ have residue two. The following
check on the separated Ward determination uses two measured,
gauge-invariant bilinears with
equation and contact rows. Its conditioning does not require the
absence of any topological sector.

For a nonempty invariant real color block put $n_o=4d_o V$ with
$d_o$ its dimension and $P=D^*D$ in this section. Use its full
field and the **common** physical expectation. Define the response

$$
 \mathcal R(R)=-\frac1{n_o}\operatorname{Re}\operatorname{Tr}
    \left\langle [R(1-D)\lambda]\,\lambda^T C\right\rangle_m,\qquad
 \widehat m=\frac{\mathcal R(P)}{\mathcal R(D-P)} .
$$

Here $R$ acts before the gauge integral. Both are prescribed raw
rows of the original polynomial. In subtracted coordinates restore
the inverse contact factor, also at coincident points. The trace
is a sum over the site diagonal of covariant products. It can
equivalently be measured by translation averaging that local diagonal.
The rows have uniform exponential tails by [Sign and locality](finite.md).
For permuted copies take their orbit, for a torus take its invariant
real space. With separate scalar parameters one performs the same
reading in each block. The common specialization uses one $m$.
There is no scalar mass parameter for the zero Lie algebra.

The calibration compares the chirality-even part of the physical
two-point function to the kinetic equation on the same columns.
Indeed on an invertible field put $Y=(1-D)D_m^{-1}$.
Then $\mathrm{chir}\,Y\,\mathrm{chir}=Y^*$, and the real trace
of $PY$ selects exactly its chirality-even part. The factor $1-D$
subtracts the unit contact from $D^{-1}$ at zero mass.
With $p=|z|^2=\operatorname{Re}z$ on an eigenvalue $z$ of $D$,

$$
\begin{aligned}
 |m+(1-m)z|^2&=p+m^2(1-p),\\
 \operatorname{Re}\frac{1-z}{m+(1-m)z}
 &=\frac{m(1-p)}{p+m^2(1-p)},\\
 \operatorname{Re}\frac{z(1-z)}{m+(1-m)z}
 &=\frac{(1+m)p(1-p)}{p+m^2(1-p)} .
\end{aligned}
$$

In particular $D-P=(D-D^*)/2$. Using $D+P$ would give
$(1+2m)p(1-p)/(p+m^2(1-p))$ and fail at positive mass.
Thus the even response with $P$ equals $m$ times the response with
$D-P$. The latter has per-mode weight $p(1-p)/(p+m^2(1-p))$.
Equivalently $Y+Y^*=2mY^*Y$ and the denominator is the trace
of $P Y^*Y$ in physical vacuum units. No new fermion is required
to read this positive expression. The measured denominator itself is
a single Majorana two-row coefficient.

For $m>0$ the ordered contraction is $-D_m^{-1}C^{-1}$, giving
exactly the displayed spectral calculation multiplied by
$\operatorname{Pf}(CD_m)$. Clear the common physical denominator.
The equality of the two measured polynomials with coefficient $m$
now holds at every field for all real $m$ by polynomial identity.
In particular at $m=0$ a saturated two-kernel wedge is killed by
the tested $D$ or $P$ on its first slot. It survives on other
physical rows. This cancellation is a property of the test and
does not change the measure or exclude any flux. Reversing the
contact conversion or a block uses the undivided identity, never
an inverse on the kernel.

## Absolute calibration on every coupling

For every even extent at least four and all $0\le m\le1$,

$$
 \frac1{144}\ \le\ \mathcal R(D-P)\ \le\ 1,\qquad
 \widehat m=m .
$$

To prove the lower bound it suffices at positive mass to bound
$n_o^{-1}\operatorname{Tr}P(1-P)$ below pointwise.
Write $X=(2D-1)S$ with $S=|H_W|\ge1/\sqrt2$.
In $X=W-1+K$ the skew part $K$ has
$\|K\|_{\rm HS}^2=2n_o$. Indeed each of the eight signed shifts
has squared coefficient $1/4$ and different displacements are
orthogonal in the trace at these extents. Write $e$ for the
represented commutator bound. The mixed terms alone enter
$[X^*,X]=2[W,K]$, so $\|[X^*,X]\|\le24e$.
The identity
$S[S,X^*]+[S,X^*]S=[X^*X,X^*]$ gives
$\|[S,X^*]\|\le 24 e\|X^*\|/\sqrt2$.
For a stronger estimate cancel the polar factor first.
Writing $U=2D-1$ one has

$$
 S^2-U S^2 U^*=[X^*,X],\qquad
 S(S-U S U^*)+(S-U S U^*)U S U^*=[X^*,X].
$$

For positive $A,B\ge b$ solve $AZ+ZB=E$ by integrating
$e^{-tA}Ee^{-tB}$ on $t\ge0$, with norm at most $\|E\|/(2b)$.
Thus $\|[S,U^*]\|\le24e/\sqrt2\le2/5$.
Using $2K=(U-U^*)S+[U^*,S]$ and $\|S\|\le7$ gives

$$
 \frac{\|\operatorname{Im}D\|_{\rm HS}}{\sqrt{n_o}}
 \ge\frac{2\sqrt2-2/5}{28}>\frac1{12},\qquad
 (\operatorname{Im}D)^2=P(1-P).
$$

Here $\operatorname{Im}D=(D-D^*)/(2i)$. This proves the claimed
margin before any independent integrations. The upper bound follows
mode by mode. Integrate with the entire positive vacuum measure,
then pass to zero by the smooth finite coefficients and $Z_0>0$.
The estimates remain valid when other blocks have zero modes by
continuity. The mass derivative of the quotient is one, all
coupling derivatives vanish, and for separate masses the Jacobian
is the identity. No unverified generic nonvanishing is involved.

## Every smaller even box

The tuning trajectory below uses $N\ge32$. At extent two
the trace of the skew part of the hop must be computed
differently. For one such axis the contribution divided
by $n_o$ is
$\tfrac12[1-\operatorname{Re}\operatorname{Tr}T_\mu^2/n_o]$
when the spin identity is included in the shift. This
follows by squaring $(T_\mu-T_\mu^*)/2$ and using
unitarity. Different axes have zero spin cross trace.
If all four lengths are two and all holonomies are the
same involution on color, the whole ratio is four times
the fraction of color fixed by that involution, since
the spin cut supplies a minus sign. In particular

| Holonomy on each axis | Fixed fraction | $\|K\|_{\rm HS}^2/n_o$ |
|---|---:|---:|
| $O(2)$ reflection on its Lie algebra | 0 | 0 |
| $SU(2)$ conjugation by $\operatorname{diag}(i,-i)$ | $1/3$ | $4/3$ |
| $SU(3)$ conjugation by $\operatorname{diag}(-1,-1,1)$ | $4/8$ | 2 |

The last centralizer has Lie dimension $4+1-1=4$.
In the first example $D$ has only zero and unit modes
and the separate trace denominator is zero. This is
a valid counterexample to imposing a pointwise lower
bound on **all** even boxes. No sectorwise ratio is used.

For the full sum let $z_{\rm ball}$ denote the explicit
right hand side in [the product bound](regulator.md).
At identity the smallest singular value of
$\operatorname{Im}D$ is at least $2/(7N_*)$, since
its square is $|\sin p|^2/(4R^2)$, $R\le7$ in the
free symbol. On the very same balls a perturbation
costs at most $16/(512\sqrt2 N_*)$, leaving
$1/(4N_*)$ or more. Hence, for every positive-dimensional
orbit, on the whole nonnegative mass cube of side one,

$$
 1\ge\mathcal R(D-P)\ge z_{\rm ball}/(16N_*^2)>0 .
$$

Indeed keep just these link balls in the nonnegative
denominator polynomial, bound its Pfaffian below by
the massless one there, and bound the full vacuum above
by $Z_1$. Pass to zero by continuity. This proves the
trace identity also in the exceptional geometries.
Only the $N_\mu\ge4$ bound is used for the uniform
absolute scale on the actual family.

## Full response and physical units

For an arbitrary tagged word write $I[O]$ for its full unnormalized
integral using the original link variables. For a parameter derivative
$\partial$ the response is

$$
\begin{aligned}
 \partial\langle O\rangle
 &= Z_m^{-1}\big(\partial I[O]-\langle O\rangle\,\partial I[1]\big),\\
 \partial I[O]
 &=\int dU\,d\lambda\,e^{\lambda^TM_m\lambda/2}
   \left[(\partial G_\beta)O+G_\beta\partial O+
   \tfrac12G_\beta\lambda^TC(\partial D_m)\lambda\, O\right],\\
 \partial D_m&=(1-D)\partial m+(1-m)\partial D .
\end{aligned}
$$

All rows, mass-dependent contacts, fixed-physical-size test factors,
path averages and gauge multipliers are differentiated in $\partial O$.
For a bare $\beta$ derivative multiply each lifted summand by the sum
of $\operatorname{Re}\operatorname{tr}L(P)/l$ over its affected faces.
If differentiating links use the full collar rule in [ward](ward.md).
Independent left sources are arbitrary before coefficient extraction.
After any exact blocking the same formula differentiates all inserted
normalized kernels too, whose empty integrals are identically one.
For a change of parameters apply the chain rule on its actual smooth
chart. No derivative of a discrete choice of periods is taken.
The mass ratio has the usual two quotient terms on its nonzero
denominator domain. The polynomial equality above makes the two
terms of each coupling derivative cancel, including the derivative
of the physical vacuum.

The canonical kinetic symbol is $2D(ap)/a\to i\gamma\cdot p$
in the specified field convention. Accordingly use the physical
condition $2\widehat m/a\to0$. At every admissible coupling the
complete *measured* numerator vanishes at zero and the denominator
has the stated absolute margin. At a positive residual the physical
reading is exactly $2m/a$. For example $0\le m\le a^2/\ell^2$ at
fixed length $\ell$ gives $2\widehat m/a\le2a/\ell^2$.
The diagonal choice must also meet the source and spectral windows.
The response calibrates the explicit mass coefficient. Identifying
this zero with the mass reading of the full renormalized local output
requires the short-distance charge and remainder estimates, separately
from this calculation.

## A common finite neighborhood

Use any positive logarithmic running family on even cubes of side at least four,
or any other simultaneous real finite couplings. There are no exceptional
values. Put $z=Z_0/Z_1$ with all masses zero or all one respectively
and let $q$ be the count of fine plaquettes with block multiplicities.
Around every real parameter point of the closed mass cube $[0,1]$
use simultaneous complex increments of every mass and every $\beta$
bounded in absolute value by

$$
 \delta=\frac{z}{10^6(1+n)^3(1+q)} .
$$

Continue the real coefficients in the two measured polynomials
holomorphically after taking their real parts on the real axis.
The rows themselves are fixed at the given links. For an increment
of maximum size $t\le\delta$ each compressed matrix has norm at
most $1+t$. Its Pfaffian costs at most $(1+t)^{n/2}<2$.
The derivative along the increment costs at most
$2\binom n2 t$ by complementary minors. The Wilson factor relative
to its original value costs at most $e^{qt}<2$ with directional
derivative bounded by $2qt$, summand by summand, including zero
collar values. Integrating the line segment bounds the change of
any original coordinate coefficient by
$4(\binom n2+q)t Z_1$. The normalized trace's sum of absolute
row coefficients before integration is bounded by $2n$ for either
response, using contraction of $D,1-D,C$ and the triangle inequality.
Thus the changes of $Z$ and of the undivided denominator are each
less than $Z_0/1000$, while their initial moduli are at least
$Z_0$ and $Z_0/144$, respectively. Relative changes are bounded
by $1/1000$ and $144/1000$.

All finite raw coefficients and their contact conversions therefore
have regular quotients on this single neighborhood, with derivative
bounds on the half neighborhood by Cauchy, costing at most
$j!(2/\delta)^j$ times the full supremum for one derivative order
$j$. For fixed bounded test rows multiply the minor bound by the
sum of absolute coefficients in their exterior expansion. Independent
copies use the product of these bounds. The radius may shrink with
the box. The real absolute margin and the exact response identity
hold on the full real interval regardless of that shrinkage.
For a smaller box use the same proof with $z$ in the
radius replaced by $z z_{\rm ball}/(16N_*^2)$ and
the lower bound on the undivided denominator replaced by
$Z_0 z_{\rm ball}/(16N_*^2)$.
