# A separated Ward determination of the soft mass

## Physical rows

Use the full [four-cut law](finite.md) and its
[supercurrent and clover](ward.md). The original measurement
[by two traces](mass.md) will serve also as a uniform check.
Here we use an independent separated measurement of the same
coefficient. Take equal sides $N$, $a^{-1}=32\cdot3^j$,
$N=3^i/a$, $i,j\ge0$, in the physical units of the fit.
Take finite positive couplings. The proof applies unchanged when $a^{-1}$ is multiplied
by any further ternary power. Use both spin chiralities,
one invariant simple orbit or the full toral block at a
time, and the common physical partition $Z$. There is
no fermion measurement for $d=0$.

Take the clover spectator $J(0)=\lambda_0^T C\cdot G_0$.
For $x=L\hat4$ take $aL=1/8,1/4$ in the chosen lift.
The current, the difference stencil and the clovers
miss the spectator. Use each scalar gauge multiplier
$h$ specified below, including $h=1$. In this section write
$A$ and $B$ for the following normalized four by four
spin matrices at each separation and multiplier:

$$
 \begin{aligned}
 B&=\left\langle [G\cdot(1-D)\lambda]_x\,hJ(0)\right\rangle,\\
 2A&=\left\langle\left[
  -\sum_{\substack{\mu\\\mathrm{axes}}}\partial_\mu S_\mu
  -\sum_{\substack{\nu\\\mathrm{axes}}}\gamma_\nu E_\nu\cdot\lambda
  +G\cdot(K-2D)\lambda+R\right]_x\,hJ(0)\right\rangle .
 \end{aligned}
$$

Here $E_\nu$ is used with its **weighted** collar derivative,
$K$ is the centered gamma difference, and $R=R_p+R_b+R_f$
contains the product, Bianchi and force terms of ward.
The numerator uses no supplied mass in the operator.
The fields and their physical action use the same mass.
A link integration by parts on the force must also
differentiate $h$ and the spectator and insert the
quadratic derivative of the full fine matrix. The above
definition needs no such integration by parts.

The identity in ward gives the first bracket in $2A$
after all four terms are combined as

$$
          -2G\cdot D_m\lambda+2mG\cdot(1-D)\lambda .
$$

The first term is a Berezin derivative. Its only contact
is at $x=0$ even with $h$, so **after** taking the full
ordered moments $A=m B$. This is true of the undivided
coefficients at each fixed supported field. If the rows
are contact-subtracted restore the full inverse contact
polynomial before using this identity. In particular the
$(1-D)$ in the denominator cannot be dropped by treating
$D$ as a contact at positive mass.

Use the real sum of entry products as the scalar reading,

$$
 \widehat m=
 \frac{\displaystyle\sum_{\substack{L,h\\\mathrm{readings}}}
                  \operatorname{Re}\operatorname{tr}(B^\dagger A)}
      {\displaystyle\sum_{\substack{L,h\\\mathrm{readings}}}
                               \operatorname{tr}(B^\dagger B)} .
$$

Form the two factors by **independent** full integrations
before taking products. This is a one-parameter condition
with all four spin rows and both distances. There is no
normalization by a conditional source coefficient. Use
$2\widehat m/a$ in physical units, since the original
kinetic symbol is $i a\gamma\cdot p/2$ to first order.
The two clover and field conversions in $A,B$ are common
and cancel. The intended condition is $2\widehat m/a\to0$.
No assumption of bare conservation, or replacement of
the fluctuating defect by its classical value, has entered.

## The two zero modes

At zero mass let $u,v$ be an oriented orthonormal basis
of a two-dimensional kernel in the inserted block. In an
adapted unitary basis the ordered two-row moment for rows
$F,H$ contains exactly

$$
 \big[(Fu)(Hv)-(Fv)(Hu)\big]\,
    \operatorname{Pf}(M_{\perp})\,\det(U)^{-1},
$$

where $U$ is the full basis matrix beginning with $u,v$,
$M_\perp$ is the congruence on the remaining slots and
the row order is the displayed field order, before moving
two left tags. This follows from integrating the two
kernel slots. It includes the Pfaffians of all other
blocks. Extra zeros give zero in a two-row coefficient.
For $B$, $(1-D)$ is the identity on these slots.
Such a term can occur in an allowed index-two sheet of
a quotient. The same kernel term in the divergence part
of $2A$ is canceled by the indicated kinetic and other
defect terms since $D_m u=D_m v=0$ there. This isolates
the explicit breaking without setting the uncorrected
separated divergence to zero. In particular on $PSU(3)$
nothing is discarded from the unit complementary flux,
whereas the vacuum $SU(3)$ index is divisible by six.
In the mass derivative take derivatives of the complete
polynomial before this evaluation, including sectors
with more than two zeros. The identity has no singular
exception by [ordered minors](finite.md).

## An absolute free separated matrix element

At identity links put $Y=(1-D)D_m^{-1}$ and use
$0\le m\le1$. At $m<1$, $Y=(D_m^{-1}-1)/(1-m)$.
For a signed spatial momentum $k$ use $B_k$ for the
spatial Wilson sum and $v_j=\sin k_j$ of
[the positive comparison](spatial.md). In this paragraph
$c=(1+m^2)/2$, $d_0=(1-m^2)/(1+m^2)$ and
$w(z)^2=1+B_k^2+|v|^2-2B_k z$.
The $\gamma_4$ entry of the symbol, read by a normalized
spin trace, is

$$
 \frac{-i\sin p_4}{2c\,[w(\cos p_4)+d_0(B_k-\cos p_4)]}.
$$

This holds also at one by the original $Y$. For completeness
the reciprocal bracket has on its cut $z>z_*=
(1+B_k^2+|v|^2)/(2B_k)>1$ positive density

$$
 \frac{\sqrt{2B_k(z-z_*)}}
 {\pi[d_0^2(z-B_k)^2+2B_k(z-z_*)]}
$$

against $(z-\cos p_4)^{-1}$. It is the upper boundary
imaginary part divided by $\pi$. The other possible
pole has positive mass by monotonicity on the interval
before the cut. There are no nonreal poles since both
terms in the denominator have negative imaginary part
in the upper half-plane. The large circle gives zero
also for $d_0=0$, and a coincident endpoint pole is
at most an inverse square root. For $z=\cosh E>1$ the
time transform of $-i\sin p_4/(z-\cos p_4)$ at positive
$L<N-1$ is

$$
 \frac{e^{-LE}+e^{-(N-L)E}}{1+e^{-NE}} .
$$

Indeed take half the difference of the two signed
geometric sums at $L-1,L+1$. Thus all spatial momenta
contribute nonnegatively at zero spatial displacement.

Take one signed momentum per spatial axis nearest
$\pi/2$ (distance $\pi/N$ here). Then
$27/10\le B_k\le33/10$. On $4\le z\le5$
one has $2B_k(z-z_*)>4$ and the denominator inside
the square brackets of the density is at most 39.
Thus the density exceeds $1/64$ and $e^{-E}>1/10$.
Keeping just this interval and this one spatial momentum
gives, on each color,

$$
 \tfrac14\operatorname{tr}(\gamma_4Y_{x0})
         \ge b_L,\qquad b_L=\frac{10^{-L}}{256N^3}.
$$

Both the spin seam and the absence of a spatial zero
mode have been used. The estimate is a lower bound
at fixed physical distance on each lattice, with
explicit cutoff dependence.

## A bounded gauge test and the physical determinant

Keep $h=1$ in the reading. For each $L$ include also
the following fixed smooth function of the links.
It is independent of the mass, the coupling fit and
the measured correlations. Let $\delta_i,p_i$ be the
[link-ball constants](regulator.md) for $N_*=N$. Set

$$
 t=\min\left(\tfrac14\min_i\delta_i,\frac{b_L}{10^5N^2}\right),
 \qquad \eta=\frac{t b_L}{10^6N}.
$$

Take a unit kinetic generator $T$ in the block under
test, in one copy for a permuted orbit. Choose an array
$V$ equal to one except for $V_2(\hat1)$ and
$V_2(x+\hat1)$, both $\exp(tT)$. In the unique small
chart of each $U_e V_e^{-1}$ multiply the original bump
$b$ of finite evaluated on the squared chord divided
by $\eta^2$ on each link. Use the sum of squared chords
for the tested orbit as a single argument, and one
argument for each of the remaining cover blocks. Extend by zero
and average over all site gauge transformations of $U$
with probability Haar. This is the extra $h$. Its
supremum is at most one. For integrating any of the
gauge-invariant spin entries with it, Haar invariance
gives exactly the integral with the unaveraged bump.
This uses the original measure, including the ordinary
unweighted separated entries as independent readings.
In particular no fermion determinant has been put
into a gauge spectator.

At $V$ only one leaf at each observation sees a changed
link, in the $12$ plane and with positive sign. The
two clover vectors are equal there to

$$
 F=\tfrac18\Pi(L(e^{tT})-L(e^{-tT})),\qquad
             t/8\le |F|\le t/4 .
$$

Use the eigenvalues of the skew generator of
Hilbert–Schmidt norm $1/\sqrt2$, $|\sin u|\le |u|$
and $|\sin u-u|\le |u|^3/6$. On the support of the
unaveraged bump all links are inside the link balls
of regulator, and the maximum chord from identity
is at most $2t$. Hence at all these arrays
$\|D_m^{-1}\|\le4N$. The two resolvent endpoint bounds
in regulator and

$$
 Y(U)-Y(1)=-D_m(U)^{-1}(D(U)-D(1))D_m(1)^{-1}
$$

give $\|Y(U)-Y(1)\|\le 512N^2t$. This difference
identity follows by clearing denominators on opposite
sides and holds at $m=1$ too. In the test orbit each
clover map differs from its value at $V$ by at most
$48\eta$ in operator norm: telescope four links in
each loop in the direct sum metric, then use the
average and six unit Clifford blades. For a permuted orbit this uses the joint chord.
The normalized trace of $\gamma_4 B$ at given links
uses $-G_xY_{x0}G_0$ with its two color contractions.
For the clovers at $V$ and $Y(1)$ this is at least
$b_L t^2/64$ since $\gamma_1\gamma_2$ commutes with
$\gamma_4$ and squares to minus one. Replacing $Y$
costs at most $(t/4)^2 512N^2t$, and the two clovers
at most $4N(48\eta)(t/2+48\eta)$. The sum of these
costs is below $b_L t^2/128$. Thus on the whole patch
the real normalized trace is at least $b_Lt^2/128$.

Let $n_c$ here count the
cover blocks, including the torus when present. Restrict
each relative link in every cover block to chord at
most $\eta/(2n_c)$. This gives bump product at least
$e^{-16V n_c/3}$ and the link-ball lower bound by
translation. With $n=4dV$ the original normalized
correlator therefore obeys

$$
 \begin{aligned}
 \tfrac14\operatorname{Re}\operatorname{tr}(\gamma_4 B)
 &\ge d_L,\\
 d_L&=\frac{b_L t^2}{128}\,
 (4N)^{-n/2}e^{-16V n_c/3}
 \left[|G/G^0|^{-1}\prod_i p_i(\eta/(2n_c))\right]^{4V}\\
 &\quad\cdot
 \left[|\Gamma|^{-1}\prod_i p_i(r_i/4)
              e^{-8/3-8\beta_i\delta_i^2/l_i}\right]^{6V}>0 .
 \end{aligned}
$$

The Wilson and Pfaffian estimates are the same link
ball bounds of regulator on the larger centered balls,
and $Z_m\le Z_1$ on the real mass cube. This uses one
common upper bound for the **whole** partition. Neither
a component nor a zero-index sector receives its own
normalization. The matrix reading has
$\operatorname{tr}(B^\dagger B)\ge4d_L^2$ by Schwarz.
In particular the scalar denominator at both distances,
including the unweighted terms, is at least
$4\sum_L d_L^2$. A small anchor suffices for the exact
identity because the residual is a multiple of the
**same** coefficient. For a second, cutoff-independent
conditioning test see [the two traces](mass.md).

## Derivatives and a common domain

For every link, field, source or bare-parameter change
differentiate the full two polynomials as in
[the complete response](mass.md). For link variation
differentiate the gauge average of the explicit bump
under the compact integral. The bare fit holds the
geometry and the two multipliers fixed. For any real
variation $d$, with $A,B$ denoting the complete lists
and $(\, ,\, )$ the real Hilbert–Schmidt pairing summed
over readings,

$$
 d\widehat m=
 \frac{(dB,A)+(B,dA)-2\widehat m(B,dB)}{(B,B)} .
$$

These are normalized rows, with an independent subtraction
of the vacuum derivative in each of them. Cleared of $Z$,
$A=m B$ holds at all real couplings and at all masses by
polynomial continuation. Consequently the mass derivative
is exactly one and the cross and coupling derivatives
are zero. The contact conversion and any independent copies
can be differentiated before the block substitutions.

For a quantitative complex neighborhood put
$z=Z_{\boldsymbol 0}/Z_{\boldsymbol1}$ at the given real
couplings, $d_*=\min_{L} d_L$ over the finitely many test
orbits and distances, and $q$ the number of fine faces
including copies. Continue each real and imaginary component
from its real coefficients before pairing. In units
$Z_{\boldsymbol1}$, the Euclidean norm of the change of
the entire undivided $B$ list for one orbit under complex
increments of maximum modulus $u$ is bounded by
$10^6(1+n)^4(1+q)u$ for
$u\le[10^6(1+n)^3(1+q)]^{-1}$.
Indeed each of the two clover row norms is below
$12(1+n)$ on the fixed support (take the small radii
of finite at most one), the factor $1-D$ has norm
one, conversion of both rows to absolute sums costs
at most $n$, there are four readings with sixteen
entries, and each coordinate minor changes by at most
$4(\binom n2+q)u$ as in mass. More sharply each clover
costs $12\sqrt{n_c}$ by the sum of squared block
norms and $n_c\le d\le n$. These bounds give the
displayed fourth power. The undivided list has real
initial norm at least $2z d_*$ in the same units.

Use maximum radius
$z d_*/[10^8(1+n)^4(1+q)]$ intersected with the
neighborhood of mass. The list changes by at most
$1/200$ of its initial norm. Its analytically continued
sum of squares changes by at most
$2/200+1/200^2$ times its initial value, and $Z$ is
nonzero on the same disk. All remaining coefficients
use the finite response and their actual radii.
In particular regularity is simultaneous on every
real logarithmic family and on the fitted family,
without choosing a new coupling after each period.
No uniform radius for negative bare masses is needed.
The identification with the mass of the local action
is a further, distinct calculation.

## The same reading with the dynamical variation

For clarity take $O=hJ(0)$ in the second form of the
[full variation](ward.md). Integration by parts on the weighted
force in $2A$ gives exactly the additional terms

$$
 \begin{aligned}
 -\left\langle \sum_{\substack{\nu\\\mathrm{axes}}}
                \gamma_\nu E_\nu(x)\cdot\lambda_x O\right\rangle
 &=\frac{g_0^2}{2}
   \left\langle\sum_{\substack{\nu\\\mathrm{axes}}}
             \gamma_\nu\lambda_x\cdot\mathcal X_\nu(x)O\right\rangle\\
 &\quad+\frac{g_0^2}{4}
    \left\langle\sum_{\substack{\nu\\\mathrm{axes}}}
        \gamma_\nu\lambda_x\cdot
        [\lambda^T C(\mathcal X_\nu(x)D_m)\lambda]O\right\rangle .
 \end{aligned}
$$

Here $\mathcal X_\nu$ acts on every gauge coefficient to its
right inside its indicated operand. In the incoming derivative
its action on its own transport contributes a sum of brackets
of identical generators, hence zero. The variation on $J$ vanishes
at this separation, the one on $h$ must be kept. These are
the equation and cubic pieces of the full local supersymmetry
identity. Substituting the breaking in that identity leaves
$2mG\cdot(1-D)\lambda$ with the signs of the first display.
Thus the divergence reading corrects for **all** the finite
defects. By itself it measures the explicit mass and cannot
certify the absence of an induced mass, a nonzero separated
limit or restoration of supersymmetry. Those require the local
action and the limiting Ward calculation.

The probability test used to supply a lower bound is allowed
to depend on the cutoff. It is one fixed member of the complete
physical source algebra at that cutoff. It is not taken to a
limiting local operator or differentiated in the box size.
In the link-ball estimate $V$ in an exponent counts sites,
whereas $V_e$ labels only the fixed center of the ball.
The ratios are used only for nonzero vacuum and nonzero sum
of squares. Outside the specified tuning sequence, on a box
too short for the two separations use the trace measurement
alone, with its full-sum margin. Where both apply they have
identical values as functions of all the real bare parameters.
