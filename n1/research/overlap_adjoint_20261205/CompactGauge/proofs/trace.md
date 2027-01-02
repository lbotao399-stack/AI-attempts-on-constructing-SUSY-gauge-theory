# Measuring the trace by a fixed mass direction

## A logarithm on the whole interval of radii

Use the [scale argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/scale.md)
with the changes below. Work on each simple A reference
at a real displacement $\delta$ where its selected
$D_i$ is positive. Hold the lattice side $D_0=3^i$
and the number of added initial steps fixed.
Take the **sum** $M=\mathsf M_++\mathsf M_-$ in
the physical units of [the pair measurement](cycle.md).
It is a single eigenline of [the tangent](tangent.md)
even at $2h^\vee=4$. The axis reflection on letters
is $i\,\mathrm{chir}\,\gamma_j$ on axis $j$, acting
linearly here. It preserves $C$, exchanges the projectors
and has determinant one, by the Clifford identities.
It conjugates the forward and backward shifts with the
reflected spin signs, hence the raw overlap, the centered
pairing and the two occupied projections. The signed
averages of the lifts and the unique short fits respect
it. Thus $M$ is even. Each term in $M$ individually
has nonzero discrete charge and zero reference mean.

Choose smooth nonnegative nonzero $f,g$ supported
in separated compact subsets of the unit ball. Use
$f_r(y)=f(y/r)$, $g_r(y)=g(y/r)$,
$t=\log(1/r)$ and $a_{q+1}<r\le a_q$. Write
$$
 G_N(r)=\omega_{A,N}(M(f_r)M(g_r)),\quad
 G(r)=\lim_N G_N(r),\qquad \widehat G(t)=r^{-2}G(r).
$$
Select analytic couplings at each fixed level first,
then the fields and the finite matrices of the
[small box](short.md). These statements use any
such subsequence. By [the full radius comparison](all_scales.md)
$$
 \widehat G(t)\left(\prod_{s=0}^{q-1}\lambda_s\right)^2
   =\frac{2d}{\pi^4}\iint
       \frac{f(u)g(v)}{|u-v|^6}\,d^4u\,d^4v+o(1).
$$
Indeed the fixed vector becomes
$a_q h_q^2(\prod_{s<q}\lambda_s)^{-1}$ times the
unit sum at $q$, and the two nonzero free cross
terms each give $d$, the dimension of this ideal.
The scaled profiles contribute $(r/a_q)^2$.
The inverse of this factor is at most $L_{q+1}^2$,
absorbed in (1)–(2) of that comparison.

Put $b=3\mathcal C/(8\pi^2)$ in the Wilson metric.
The tangent bound makes
$\log((\prod_{s<q}\lambda_s)/\beta_q)$ Cauchy.
By [the fitted slope](fit.md),
$\beta_q/t\to b$, since $|\log(r/a_q)|\le\log L_{q+1}$
is negligible compared to $\log H_q$ with $H_q=a_0/a_q$.
Thus for some $B>0$
$$
                   t^2\widehat G(t)\longrightarrow B.             \tag{1}
$$
The same proof applies on the reference four-space
selection using the cell version at bounded deficit.
For a fixed word $Y$ away from this ball the covariance
of the pair with $Y$ is bounded by
$$
                       C_Y r^{2+27/10}.                            \tag{2}
$$
Indeed restore the same mass factors on (2) or (3)
of [the terminal estimate](all_scales.md), absorbing
$P_q^C L_{q+1}^C$ in $C H_q^{1/10}$. We use (2)
only for separated insertions of a fixed tensor
and its trace.

## Changing the action only

In $\partial_\delta G_N$ keep the two original bare
coefficients fixed, including all inverse matrices.
For each fixed period we prove
$$
 \limsup_{N\to\infty}
 \left|\frac{\partial_\delta G_N(r)}{G_N(r)}
                 +2\frac{\beta_q'}{\beta_q}\right|=o(1/t),
 \qquad \lim_{q\to\infty}\beta_q'=\beta'_\infty
              \in[398/399,400/399].                                \tag{3}
$$
A prime on a selected coupling denotes its analytic
derivative. To see the second assertion sum the
Cauchy bounds of [the fit](fit.md) starting at $s$.
For $Z(v)=1+\log v$ and $l\ge s$ this gives
$|\partial_\delta(\beta_l-\beta_s)|\le1/(399Z(x_s))$
uniformly in the cutoff. It also proves the limit
of the actual bare derivatives, since the collar
shift is fixed.

Restart the fit at $\beta_s=c_s+\eta$,
$|\eta|\le r_s/2$ with $r_s=x_s/Z(x_s)^{30}$.
Above $s$ the displacement of the image is at most
$r_s/2+(r_l-r_s)/4$ on the same trial balls.
Use the contraction there. The actual point has
$|\beta_s-c_s|\le r_s/4$ so the disk of radius
$r_s/4$ about it is available. All later maps agree
on the common solution by uniqueness. The columns,
the mass eigenline and $\log\lambda_l$ are holomorphic
there by the complex one-child bounds and the
near-identity estimate on $\Lambda_l$ of
[the tangent proof](tangent.md). Symmetry of the
matrix continues from the real interval. The
real tangent estimate starting at $s$ holds on
the entire diameter, using the same stationary
increments, trial real bands and initial column at
the bare end.

For a holomorphic function bounded by $A$ on a
disk of radius $R$ and by $a$ on its real diameter,
the derivative at its center costs at most
$a^{1-2v} A^{2v}/(vR)$ for $0<v\le1/2$. Indeed in
either half disk at scaled radius at most $v$ the
harmonic measure of the arc is at most
$4\arctan(v)/\pi\le2v$, by the square of the
fractional linear map $(1+z)/(1-z)$. Apply the
subharmonic inequality to the logarithm and then
Cauchy. The case $a=0$ follows by identity.

Divide $[q,N)$ at the first successive levels where
$x$ at least doubles from its last value, cutting
the last interval at $N$. On a block starting at
$s$ the sum of
$\log\lambda_l-\log(\beta_{l+1}/\beta_l)$ has
complex bound $C x_s$ by the minimum level spacing.
Its real bound is $C Z(x_s)^2/S_{x_s}$ by the
tangent interval estimate, including the exponentially
small inverse size. Use $v=1/Z(x_s)$ and the bound
on $\beta_s'$. Summing the resulting bounds gives
$$
 \left|\partial_\delta
  \sum_{\substack{q\le l<N\\\mathrm{levels}}}
                \log(\lambda_l\beta_l/\beta_{l+1})\right|
       \le \frac{C Z(x_q)^{33}}{x_q S_{x_q}}=o(1/t).
$$
The numerator divided by $S$ eventually decreases,
so the reciprocal $x_s$ gives a geometric sum.
This subdivision permits a varying ratio schedule.

At a variable displacement the fixed microscopic
field is a fixed multiple of the unit mass at $q$
on $h_q^2(1,1)^T$ times $\prod_{q\le l<N}\lambda_l$.
This follows by inverting the child identity from
the bare level only down to $q$. The scalar
increments of the unit pair from $q-K$ upwards,
divided by $(r/a_q)^2$, differ from the positive
free integral in (1)'s proof by $C P_q^C\epsilon_q$
on the real restart diameter at $q-K$ for large
enough $N$ at this $q$. Here $K,P_q,\epsilon_q$
are those of [the window](all_scales.md). Use
that proof down to $q-K$ only, including the
finite start comparison. The complex bound there
is $C P_q^C$ by the absolute separated estimates.
Apply the disk inequality with $v=1/8$ to the
difference. Its derivative is $o(1/t)$ since
$\log P_q=(1+\log\log x_q)^3$ and
$-\log\epsilon_q=(1+\log\log x_q)^4$.

Earlier scalar increments have derivative sum
bounded by $C P_q^C\sum_{s<q-K} M_{s,q}^{-2.9}/r_s$
over levels. For $s<q/2$ the exponential in $q$
suffices, and on the remaining levels use
$x_s\ge c q$, $x_q\le C q(1+\log q)$ by the
delayed step increment. This is again $o(1/t)$.
After extracting the scalar increments the
terminal numerator in units of $e^{u_0}$ costs
$C_{D_0}P_q^C H_q^{-2.9}$ on a fixed disk by (2)
of [the terminal estimate](all_scales.md).
The denominator is bounded away from zero on a
smaller disk at this point by analytic convergence.
Cauchy gives the same bound for this derivative.
Dividing by the measured unit pair, uniformly away
from zero in these units, leaves
$2\beta_N'/\beta_N-2\beta_q'/\beta_q+o(1/t)$
for the logarithmic derivative. First send $N$
to infinity at fixed $q,r$. This proves (3).
The selection of analytic functions has not been
used to differentiate a subsequential physical field.

## An integrated dilation

Choose the symmetric representative of
[the mixed tensor](multiplet.md), centered at the
A mean. It can be chosen with the full linear signed
symmetry since the two reflected currents have
reciprocal phases by their mixed normalization,
the removal of both curls is unique and their
symmetric parts agree. Take its trace
$\theta=\operatorname{tr}\Theta$ and put
$$
 H(r)=\omega_A(T(\theta,M,M)(1\otimes f_r\otimes g_r)).
$$
Here $T$ denotes the completed product with the same
singletons as in $G$. Take a smooth cutoff $\chi$
equal to one in a fixed neighborhood of the origin
and supported in a coordinate ball independent of $r$.
Use the vector test $x\chi(x)$ on the stress divergence.
Near either mass diagonal use the
[normal-order formula](line.md) and
[the translation action](inversion.md). The other
mass is a separated spectator. The order-zero contact
gives $\partial_\nu M(x_\nu f_r)$ with the sum
over Euclidean axes and its second-position version.
At first normal order the contracted coefficient has
top three, is a scalar and is even under the linear
reflection. It is a multiple of $M$. Indeed the
other signed mass combination is odd and the axial
vector is not scalar. A number on one of the two
diagonals would multiply the zero mean of the
other mass. Higher derivatives of the linear test
vanish. No joint diagonal of the two masses occurs.
On the tensor side differentiation of $x\chi$
gives $\theta(\chi)$ and the tensor on
$x_\nu\partial_\mu\chi$. The latter and
$\theta(1-\chi)$ obey (2). The orbital terms are
$r\partial_r G-8G$ by integration by parts.
For some constant $c'$ independent of $r$ this proves
$$
        r^{-2} H(r)=-\partial_t\widehat G(t)+
                   c'\widehat G(t)+O(e^{-27t/10}).                 \tag{4}
$$

In particular $\theta$ is nonzero in the centered
quotient on each such A box and on four-space.
If its class were zero, first choose an exactly
traceless symmetric lift by subtracting the trace
part, a null that does not change either conserved
shell at separation. Apply the same argument to
this lift. Its left side is identically zero even
at contacts. Equation (1) then implies that the
logarithm of $\widehat G(2T)/\widehat G(T)$ is
$c'T+o(1)$, while (1) gives $-2\log 2+o(1)$.
Use the continuous logarithm near the positive
ray after multiplication by $t^2$. This is
impossible. The two traces of (1) of
[the multiplet](multiplet.md) are exchanged up to
nonzero factors by reflection. Their average is
$\theta$. Consequently both trace descendants
and both coefficients $r,\bar r$ in that formula
are nonzero.

## The raw Wilson insertion on every return

Use $\mathsf P_N$ for the sum of
$1-\operatorname{Re}\operatorname{tr}_L(U_{\mathsf p})/l$,
sharing a face at its four corners and using the actual
corrected face in a lifted presentation. All identity
factors drop out of connected differences. The only
term in the microscopic measure derivative on this
copy is $-\beta_N'\mathsf P_N$. This statement follows
before changing variables. In particular the auxiliary
conditional laws, the initial collar, and the bare mass
fields in this derivative supply no further terms.

In the signed even scalar space through top four, modulo
numbers, there are exactly two quotient representatives,
$\theta$ and $M$. Indeed the two curvature squares are
exchanged by reflection and their mixed product has no
scalar. The two opposite-chirality differentiated kinetic
scalars contract with $C\gamma_\mu$ and
$C\gamma_\mu\mathrm{chir}$, of which only the first
is even. The Dirac row removes it in the free quotient.
The derivative of the axial vector is odd in its scalar
part. A differentiated signed pair has opposite
inversion. This counts the whole space by the
[equation rank](equations.md), and the preceding
nonzero test and discrete charge separate the two
representatives. In particular taking the larger
signed-even space here does not require a cyclic
projection of a raw equation on a twisted bundle.

Use (3) of [the incident decomposition](incident_rows.md)
on the Wilson insertion at top four. Its rooted price
is $C_\eta H_N^\eta$ since there is no inverse
lattice spacing in the plaquette sum at each site,
its derivatives are bounded on the compact group and
the failed assignments have the flag price. Choose
the lift of the above two representatives as part
of the fixed complement. The plane may be taken
invariant under the signed group by using an invariant
section of the raw leading rows. Explicitly take an
equivariant right inverse on their free minor by
averaging its conjugates before the effective change.
All averaged columns have the same required leading
readings and error bound. The linear signed maps
intertwine the raw differentiation rules and total
differences, as well as the effective projection.
We obtain, with the singletons including their numbers,
$$
 -\beta_N'\mathsf P_N(j)
   =x_N O_N(\theta;j)+u_N^{\,M} O_N(M;j)
                       +R_N(j)+G_N^{\rm rem}(j)+\text{number}.     \tag{5}
$$
Here $j$ is a smooth test, $R_N$ consists of the
**unprojected** raw equations and the remainder
obeys the distinguished estimate there with
$K_N=1+|x_N|+|u_N^{\,M}|$. The coefficient $u_N^{\,M}$
is unrelated to an unmarked scalar. The entire
decomposition is performed on the reference with
its original stencils and readings.

Test (5) on A against a separated $M$ with
nonzero limiting mass pairing on these tests,
which exists by (1). The left side, $\theta$ and
the number give zero by charge. The raw equations
hit only distant inputs and the remainder satisfies
(1) of [the reduction](reduction.md). Its singleton
number drops out here. Thus at this fixed box
$$
    |u_N^{\,M}|\le C_i K_N H_N^{-1/20},\qquad
           K_N\le 2(1+|x_N|)
$$
for sufficiently late cutoffs. This is a detection
on A of a potentially relevant coordinate. The
test would be invalid on some other returns.

Let $H_N^{\rm tr}(r)$ be the cutoff completed
expectation defining $H(r)$ with its actual trace
mean subtracted times $G_N(r)$. Differentiating the
two separated masses gives
$$
 \partial_\delta G_N(r)
     =x_N H_N^{\rm tr}(r)+c_N G_N(r)
                  +O_{i,r}((1+|x_N|) H_N^{-1/20}).                \tag{6}
$$
To verify the error, first remove the numerical
singleton in the connected difference. For the
field terms in (5) subtract the exponent terms
that complete their products, as in step 3 of
[the incidence proof](reduction.md). The completed
term of $u_N^{\,M}$ is bounded at fixed $r$ before
multiplication by this small coefficient. Retain
its subtraction terms. For the remainder use the
same proof's distinguished estimate and for the
equations its step 4 with both orders of a double
hit. Any surviving larger set consumes just one
mass since the supports are disjoint. A double
hit across both costs an exponential at their
fixed separation from the same marked chain,
even after the polynomial growth. Each new
pending insertion has price
$C_\eta K_N H_N^{-1+\eta}$ at top at most
$4+3-4=3$. In (3) of the incident decomposition
**at this new top** its field coefficients cost
$C_\eta K_N H_N^{2\eta}$ by the forward product
on the lowest weight, which costs at most
$C_\eta H_N^{1+\eta}$. The signed even scalar
field can only be $M$ without derivatives.
All numerical terms, even with derivatives,
multiply a zero other mean. Equation rows again
have just distant hits. To absorb the factor
$H_N^{2\eta}$ on the remainder use the stronger
one-child gain before taking the final exponent.
Indeed in the missing-shift recursion of
[the equations](equations.md) at this top the
per-level gain is $C_j^2/L_{s+1}$, and the
distinguished recursion of [the reduction](reduction.md)
allows $1/10$ in place of $1/20$, since the multiplier
is $C_j L_{s+1}^{-1+\eta/2+1/10}$ and the scalar
tail exponent is $9/10$. Here the bare start is
$N$ on both sides and no moving-start comparison
is required. With $\eta<1/100$ this proves the
claimed error. The $M$ contributions are absorbed
into one coefficient $c_N$ independent of the two
profiles and of $r$. One may equivalently average
the entire two-input operation over signed maps
before decomposing the output. These estimates
cover a three-mass product even when three equal
charges are neutral together.

## The coefficient and its sign

If $\max(|x_N|,|c_N|)$ were unbounded, divide (6)
by it and take a limit of the two normalized
coefficients. At every sufficiently small fixed
$r$ the left side would tend to zero by (3).
The resulting nontrivial constant relation between
$H$ and $G$ contradicts (4) and (1), by the same
integration over $[T,2T]$. Thus both coefficients
are bounded. Along any convergent subsequence put
$\kappa_i=-\lim x_N$. Divide (6) by $G_N$ and take
the cutoff limit at fixed $r$. By (3) and (4),
for a constant $c$,
$$
 \kappa_i\partial_t\log\widehat G+c+O(t^2 e^{-27t/10})
             =-2\beta'_\infty/(bt)+o(1/t).
$$
Integrate from $T$ to $2T$. This gives
$-2\kappa_i\log2+cT+o(1)=-2\beta'_\infty\log2/b+o(1)$,
hence $c=0$ and the same limit on every subsequence,
$$
         x_N\longrightarrow-\kappa_i,\qquad
         \kappa_i=\frac{8\pi^2}{3\mathcal C}\,\beta'_\infty>0.     \tag{7}
$$
For the defining octet this is $4\pi^2\beta'_\infty/27$.

In any difference of vacuum evaluations annihilating
constants, (5) now leaves just $-\kappa_i\theta$.
Indeed the raw equations have zero empty hit on
each return, the charged coefficient tends to zero
against the bounded fixed-side singletons, and
the remainder after its **same** numerical correction
is small by [the winding estimate](periodic.md).
For the P ratio use (2) there and analytic convergence
of the compensated numerator and denominator at
$D_i>0$. We obtain
$$
       \partial_\delta r_i
         =-4\kappa_i D_0^4 e_i r_i .                               \tag{8}
$$
This identifies $e_i$ wherever $r_i>0$, independently
of later subsequences at that fixed displacement.
It gives no assertion of a sign in a finite torus.
