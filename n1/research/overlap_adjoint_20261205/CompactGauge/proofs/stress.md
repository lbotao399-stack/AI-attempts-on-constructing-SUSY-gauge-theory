# Displacement and the odd bracket before the mass fit

## Even changes and the exact divergence

Use [the elementary domain](endpoints.md) with the
[ordered products](products.md) and select a gluino slot in an
undifferentiated invariant vertex. Put $X=ax$, $y=x+\hat\mu$,
$Y=ay$. Let $v$ be a smooth periodic vector on the compact lift.
Use the Euclidean metric to identify its components with lower
ones. In these formulas summed directions are Euclidean contractions.
With $\nabla_\nu$ the signed centered difference in lattice units,
use the even changes

$$
 \begin{aligned}
 \delta_v U_{x\mu}&=\frac1{2a}\sum_{\substack{\nu\\\mathrm{axes}}}
       (v_\nu(X) F_{\nu\mu}(x) U_{x\mu}
              +v_\nu(Y)U_{x\mu} F_{\nu\mu}(y)),\\
 \delta_v\lambda&=\frac1{2a}\sum_{\substack{\nu\\\mathrm{axes}}}
                                     \{v_\nu,\nabla_\nu\}\lambda,\\
 L_v\lambda&=\frac1{2a}\sum_{\substack{\nu\\\mathrm{axes}}}
                \gamma_\nu\{v_\nu,D_m\}\lambda,\qquad L_v U=0 .
 \end{aligned}
$$

Here the braces symmetrize with scalar multiplication. Start with
real link tangents and extend linearly. Berezin divergences are
minus the traces of the indicated linear changes. The first is
zero by absence of diagonal hops. Retain the second in full.

In a representation block put
$K_L=-\sum_{\substack{i\\\mathrm{orthonormal\ generators}}}dL(T_i)^2$,
which commutes with the block and has trace half its Lie dimension.
For oriented forward plaquettes in their corrected lifts the
Haar divergence is

$$
 \operatorname{div}\delta_v=\frac1{4a}
 \sum_{\substack{x,\mu,\nu\ne\mu,L\\\mathrm{sites,\ axes,\ blocks}}}
 (v_\nu(X)+v_\nu(Y))\operatorname{Re}\operatorname{tr}
  K_L[L(P_{\nu\mu}(x-\hat\nu))-L(P_{\nu\mu}(x))].
$$

Indeed contracting the Lie projection with $-2dL(T_i)$ removes
the projection. The outgoing edge occurs at the end as inverse
or the start as direct. In the two skew differences the insertions
are $-P T_i-T_i P^{-1}$ and $T_i P+P^{-1}T_i$, in represented
coordinates. The clover factor $1/8$ and cyclicity give respectively
minus and plus half the real trace with $K_L$. The incoming right
derivative gives the same two traces. Differentiating its rotation
contracts a bracket with two equal slots and gives zero. Use the
whole block sum for component permutations. At a constant profile
the divergence telescopes. The diagonal bond term of minus this
divergence after summation by parts is

$$
 -\tfrac14\sum_{\substack{\mu\ne\nu,L\\\mathrm{axes,\ blocks}}}
     \operatorname{Re}\operatorname{tr}K_L
          [L(P_{\nu\mu}(x))+L(P_{\nu\mu}(x-\hat\mu))] .
$$

Its identity value is $-3d/4$, giving $-6$ in dimension eight.

## Opposite chirality at the links

Use commuting spinor profiles $\xi,\zeta$ of opposite chirality,
$q_\xi=a^{-1/2}Q_\xi$ of [ward.md](ward.md), and
$A=q_\xi q_\zeta+q_\zeta q_\xi$. Put
$v_\rho=\xi^TC\gamma_\rho\zeta$ and
$\gamma(v)=\sum_{\substack{\rho\\\mathrm{axes}}}v_\rho\gamma_\rho$.
The dyad identity is
$\xi\zeta^TC+\zeta\xi^TC=\gamma(v)/2$. The dyad is off diagonal,
its axial traces vanish by skewness and its vector traces are
$2v_\rho$. On a direction $\mu$ let
$L_x(\xi)=\sum_{\substack{i\\\mathrm{colors}}}
 (\lambda_x^{iT}C\gamma_\mu\xi_x)T_i$. The bilinear from one
end of the link is

$$
 \begin{aligned}
 H_{x\mu}&=\{L_x(\xi),L_x(\zeta)\}\\
 &=\tfrac14\sum_{\substack{i,j\\\mathrm{colors}}}
 \lambda_x^{iT} C(2v_\mu(X)\gamma_\mu-\gamma(v(X)))
                          \lambda_x^j [T_i,T_j].
 \end{aligned}
$$

Odd exchange yields the commutator and spin symmetrization gives
the dyad. The two ends of the same link give, per Lie block,

$$
 AU=-4\delta_v U+\frac{g_0^2}{4a}(-H_{x\mu}U+U H_{y\mu}),\qquad
 A\lambda_x^i=\frac2{g_0\sqrt a}
       ((q_\xi G_x^i)\zeta_x+(q_\zeta G_x^i)\xi_x).
$$

Indeed the cross-end products cancel by the odd Leibniz sign.
The shift on one end gives $-\xi^TC[G^i,\gamma_\mu]\zeta/a$,
equal to $-2\sum_{\substack{\rho\\\mathrm{axes}}}v_\rho
 F_{\rho\mu}^i/a$. The remaining link product is Lie valued,
zero on central directions. In the spinor formula vary all four
actual leaves of every clover, including the projection. This
is linear in $\lambda$ at bounded offsets. The divergence of $A$
vanishes by adding the two orders of the divergence-free odd
changes on a test, without deleting the bilinear link part.

## The physical combination

For any of these even fields $V$ with $V\lambda=B\lambda$ set
$W=G_\beta$. The insertion for the whole change is

$$
 I_V=-V_U\log W-\tfrac12\lambda^T
 (B^T CD_m+CD_m B+C V_U D_m)\lambda-\operatorname{div}V .
$$

For $V_U U_e=R_e U_e$ the hop derivative in $H_W$ is
$-\mathrm{chir}[(1-\gamma_\mu)\operatorname{ad}(R_e)T_e
 -(1+\gamma_\mu)T_e^*\operatorname{ad}(R_e)]/2$ with single-bond
signed hops. Insert it in each position of the sign series
before multiplication by $(1-m)\mathrm{chir}/2$.
Vary both the real characters and convolutions in $W$.
The quartic term when $V=A$ is retained. Use the weighted
derivatives at zeros.

Let $O$ be the already prescribed word. Write $V_s$ for variation
of the selected surviving gluino only, without a permutation sign.
The other terms vary all remaining slots, links, paths, terminal
function, clovers, hopping and subtraction matrices by
[the complete differentiation rule](first.md) with even signs.
The normalized stress combination is

$$
 \langle I_V O-(V-V_s)O+\Delta_s\rangle
              =\langle\widehat V_s O\rangle,\qquad
 \Delta_s=\widehat V_s O-V_s O .
$$

This follows from Haar and Berezin integration. The following
specifies $\widehat V_s$ by its finite kernels independently of the
expectation. Raise the field-component degree of the marked vertex
by one, including partial hits. Use its row $K(x,y)/a$ from the
actual change. At full mixed assignment replace the row times test
by

$$
 \big[K(x,y)\Phi(\ldots,Y,\ldots)
       -K^0(x,y)\Phi(\ldots,X,\ldots)\big]/a ,
$$

where $K^0$ freezes all variation profiles at $X$ with links fixed.
Use the same original or common equation path on both terms.
Keep the original equation correction. In new contacts on the
Dirac row use the polynomial through $\lceil\alpha^2\rceil$
in both terms. The untouched row remains exact. Subtract the old
sum of partial matchings missing the slot with just its row varied.
This describes the finite change including changes of components
touching other slots of the same vertex. A common untouched Dirac
factor may also be localized in this difference on both sides
at the negligible error of endpoints.md. Thus the contact range
is at most $C a(\alpha^5+H)$ apart from the given exterior paths.
To mark the whole vertex sum these slot changes, using the sum of
the corresponding $V_s$ in the combination.

For each fully hit marked row the difference costs at most
$C|y-x|$ times its envelope after division by $a$, with first-order
error $C a|y-x|^2$. At other vertices use products.md. For the
Dirac kernel the absolute first and second moment tails beyond
degree $l$ cost
$C\sum_{\substack{j\ge l\\\mathrm{series}}}(1+j)^6(97/98)^j$
by the sign expansion and number of sites in range. First work
at fixed degree, replacing the short transports by identity in
local tree frames in mean square, then remove the tail using
the doubled smear moment bound. At fixed degree the differentiated
projection of a flat clover is identity on the Lie subspace.
The estimates use the ball of endpoints.md with an extra three
derivatives on profiles and tests. They extend the combination
to bounded terminal readings. A separate terminal derivative is
initially defined on smooth functions.


## The three slot contacts

Use the common return and apply all derivatives to independent
arguments before identifying $Y=X$. With the original mixed
$-C^{-1}$ and slot signs, the three operators on $\Phi$ are

$$
\begin{aligned}
 D_v\Phi&=\sum_{\substack{\rho\\\mathrm{axes}}}
   [v_\rho\partial_{Y_\rho}\Phi+\tfrac12(\partial_\rho v_\rho)\Phi]1,\\
 T_v\Phi&=\tfrac{1-m}2\sum_{\substack{\rho\\\mathrm{axes}}}
 [\gamma(v)\gamma_\rho\partial_{Y_\rho}\Phi+
             \tfrac12\gamma(\partial_\rho v)\gamma_\rho\Phi],\\
 A_{\xi,\zeta}\Phi&=
 \sum_{\substack{\rho\\\mathrm{axes}}}
 [-4v_\rho1+\gamma(v)\gamma_\rho]\partial_{Y_\rho}\Phi\\
 &\quad+2\sum_{\substack{\rho\ne\sigma\\\mathrm{axes}}}
 \gamma^{\rho\sigma}
   [\zeta(\partial_\rho\xi)^TC+\xi(\partial_\rho\zeta)^TC]
                                  \gamma_\sigma\Phi .
\end{aligned}
$$

The first moments of the centered shift and $D_m$ are one and
$(1-m)\gamma_\rho/2$, respectively, by their symbols. The
symmetric endpoint weights give the halves. For the bracket
the flat curl derivative on a direction $\sigma$ in plane
$\rho\sigma$ has multiplier
$(e^{it_\rho}-1)(1+e^{-it_\rho})(1+e^{-it_\sigma})/4$.
Including the two endpoints gives
$2i\sin t_\rho\cos^2(t_\sigma/2)$, with first moment two.
Insert the endpoint dyad
$\zeta(X)\xi(Y)^TC+\xi(X)\zeta(Y)^TC$ between the blade
and $\gamma_\sigma$. At equality use

$$
 \sum_{\substack{\sigma\ne\rho\\\mathrm{axes}}}
        \gamma^{\rho\sigma}\gamma(v)\gamma_\sigma
                  =-4v_\rho 1+\gamma(v)\gamma_\rho.
$$

For the original independent paths project the **marked color**
onto the Lie center in these three formulas. Indeed at zero
offset the frozen difference vanishes. At nonzero offset all
other slots at the selected vertex have offset zero. The two
distinct transport matrices in [the joint rule](products.md)
are independent in this marginal on the connected group. The
single shifted semisimple adjoint averages to zero. The center
is unchanged in the common component frame, also when the
selected vertex is a linear central invariant. This argument
does not erase the four-offset correlations of products.md.

## Displacement and comparison of lifts

For $q$ slots with common returns, sum $D_v$ over the slots
at a selected vertex. On the diagonal the derivative of the
free position acts on its own vertex and all $q$ equation
arguments. Integration by parts therefore replaces the test by

$$
             -v\cdot\partial_X\Phi+
                 (q/2-1)(\operatorname{div}v)\Phi.
$$

Here $\partial_X$ acts on the original vertex argument only.
The displacement coefficient is one in every direction. For
a two-slot color metric with two equations first select two
distinct spin slots using their $C$ rows. Use equal colors and
$v=e_\rho$ near the support, with test
$(Y_{1\rho}-X_\rho) f(X)$ and diagonal cutoffs. The result is
$-\int f$ by the negative crossing sign. For four distinct
spin slots with two adjacent metrics, all equation colors
equal and test $f(X)$ near the contact, the sign is positive.
The result is $2\int f\operatorname{div}v$, nonzero for a bump
on a region of positive divergence. Both examples use terminal
one and work in a single cell.

The four opposite-chirality basis dyads span the vector components
by nondegeneracy of $C$ and the full two-by-two off-diagonal spin
block. For an arbitrary smooth compact vector expand in that
basis and put each scalar coefficient on either spinor with
equal weights, the other constant near support with a signed
smooth cutoff. The differentiated dyad in the last line then
equals $\gamma(\partial_\rho v)/4$. The combination
$A+4\delta_v-2 L_v$ has contact

$$
 m\sum_{\substack{\rho\\\mathrm{axes}}}
 [\gamma(v)\gamma_\rho\partial_{Y_\rho}\Phi+
          \tfrac12\gamma(\partial_\rho v)\gamma_\rho\Phi] .
$$

It vanishes on $m=\alpha^{-1/8}$, uniformly with the prescribed
spectators. For general lifts add the last sum of $A_{\xi,\zeta}$
with the bracket there diminished by $\gamma(\partial_\rho v)/4$.
For example near the test support lift the constant vector
$e_\rho$ with positive $\xi$ and negative $\zeta$. Multiply the
two profiles in each pair by $e^{X_\rho},e^{-X_\rho}$ respectively,
using reciprocal smooth positive extensions. The vector stays
fixed while the differentiated dyad changes by
$\gamma_\rho\,\mathrm{chir}/2$ from chirality on its right.
The extra matrix is
$\sum_{\substack{\sigma\ne\rho\\\mathrm{axes}}}
\gamma^{\rho\sigma}\gamma_\rho\,\mathrm{chir}\,\gamma_\sigma
=3\,\mathrm{chir}$. Mark a chiral slot in the two-slot test
with $f(X)$ alone. Its signed coefficient detects this change.
On original returns the central projection just derived applies
to both lift calculations. All these contacts concern the full
even Ward combinations with their divergences and changes of
prescription. No continuum charge algebra has been assumed.

