# The six two-letter responses on the fitted trajectory

## From the actual child sum to two eigenlines and a vector

On one simple ideal of real dimension $d$, take the Wilson color
inner product in [the history](history.md), and let $X$ be the
centered letter of [the frame](frame.md). Use its color metric
in the six pairings
$$
 \mathsf M_\pm=X^TC P_\pm X/2,\qquad
 \mathsf A_\mu=X^TC\gamma_\mu\mathrm{chir}\,X/2.
$$
Here $P_\pm=(1\pm\mathrm{chir})/2$ and $- \mathsf M_+-\mathsf M_-$
is the exponent derivative in [the mass fit](refit.md).
Write $U_s^o$ for the [weight-three column](columns.md) at root $o$,
$P_s=P_3/h_s^2$ for its physical reading and $H_s^o=h_s^2 U_s^o$
in this section. With $L=L_{s+1}$, $M_s$ the weight-three matrix
of that column and $T_s$ its one-child map,
$$
 L^{-1}\sum_{\substack{u\mapsto o\\\mathrm{children}}}T_s H_{s+1}^u
 =H_s^o\Lambda_s,\qquad
 \Lambda_s=L^3(h_{s+1}/h_s)^2 M_s.
$$
An emitted scalar remains recorded on the support. Use two distance
moments and six derivatives in the estimates below. Divide the marked
norm, including the emitted number, by $h_s^2$. In this norm one step
at a single child satisfies
$$
\begin{aligned}
 L^3(\|T_s G\|+|u_s(G)|)&\le C_j(|P_{s+1}G|+L^{-1}\|G\|),\\
 |L^3P_s T_sG-P_{s+1}G|&\le C_jL^{-1}\|G\|.
\end{aligned}
$$
Indeed split off the compact pair of the same reading. Subtracting
its two constant ends leaves a first difference on the remainder.
A contraction costs $L^{-j-3}$, four ends cost $C_j L^{-6}$,
and a scalar minus its constant starts at two curls, $C_jL^{-4}$.
Use the short ball, both signed mask corrections and the long
input estimate of [one child](columns.md). In the reduced norm
apply these bounds with two moments directly, retaining the original
cover threshold and the original masks. The two moments pay the
first difference out to $L$ and the tail ratio
$(1+r/L)^2/(1+r)^2$ beyond $L$. Decreasing the slot weight costs
at most four in this norm and preserves the reading. The same
choice of neighboring bounds as for the column gives
$\|\Lambda_s-1\|\le1/4$.

The [discrete phase](marks.md) separates the signed plane from the
four mixed pairs. The two Weyl squares are exchanged by reflection,
and the pair conjugation makes their matrix real. It has eigenvalues
$\lambda_s,\lambda'_s$ on $(1,1)^T,(1,-1)^T$. They agree if
$2h^\vee>4$. If $2h^\vee=4$ we compute **both**. Pair flips
separate the axes of the neutral vector. The orbit of the placements
under signed permutations and the reflection give one real
$\lambda_s^{\rm a}$. In particular all six eigenvalues are positive.
The component group only transports these whole lists to isometric
copies. The following estimate is on the untwisted reference used to
choose their common coefficients. For either $\lambda^B=\lambda$
or $\lambda^B=\lambda'$ and $i\le t\le N$,
$$
 \left|\log\prod_{s=i}^{t-1}\lambda_s^B-\log(\beta_t/\beta_i)\right|
 +\left|\log\prod_{s=i}^{t-1}\lambda_s^{\rm a}\right|
 \le C\left\{\frac{(1+\log x_i)^{1/100}}{n_i}
                 +\frac{(1+\log x_i)^2}{S_{x_i}}\right\}.
$$
Here $\beta_s$ is the real inverse coefficient of [the fit](fit.md).
No conservation law for the axial insertion is used.

## Retained terms before the physical contraction

We use the [tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_window_tree_dec25.md),
[one Gaussian pair](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_window_loop_dec25.md),
[regular placement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_window_match_dec25.md)
and [varying-order recursions §§2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_schedule_tangent_dec26.md)
with the following data. At the raw end project both slots on
the actual two lists. On the cover transfer the open pair with
the displayed child sum, keeping Taylor degrees zero, one and two
in the stationary link. Call this tree $F_s$. Its flat reading
is one by the principal multiplier. At each positive link order
complete the lower tensors by parallel transport and projection
first. The residual gauge identity annihilates a gradient in each
argument and hence gives a sum on based circulations. Keep closed
terms separately.

Write $\mathcal T$ for the full flat transfer at wave zero,
$W,V$ for the incoming unmarked and marked corrections and $F$ for
the incoming pair, with the child factors understood. Use a
square-zero variable $\mu$ on the marked occurrence. For $Y_1,Y_2$
the linear and quadratic terms of the stationary excitation exponent
at fixed coarse identity, including that occurrence, let $Q+\mu Q'$
be the positive exterior degrees of the unit slice average
of $Y_2+Y_1^2/2$. With $D_s,D'_s$ the wave derivatives on the two
rows, retain from zero initial corrections
$$
\begin{aligned}
 W_s&=[\mathcal T W]_{>0}+\beta_{s+1}^{-1}Q+\zeta_sD_s,\\
 V_s&=[\mathcal T V+\mathcal T(WF)-(\mathcal TW)(\mathcal TF)]_{>0}
     +\beta_{s+1}^{-1}Q'+\zeta_sD'_s-\alpha_s F_s(0).
\end{aligned}
$$
The diagonal antiperiodic wave test of $W_s$ and the full pair
reading of $V_s$ vanish. The first wave divisor has modulus at
least $1/2$ by the fit. Both ends of the insertion receive $e^{-z/2}$
at zero momentum, giving reading $-1$ on $D'_s$. Take the mark
in each of the three eigenspaces. Expanding a second square-zero
variable on $W,V$ in the normalized logarithm gives exactly the
connected difference. Every surviving $WF$ has a joining contraction,
so at most four slots remain. The translate of $W$ is fixed in the
joining sum. The closed pair times $\mathcal TW$ cancels. The
covariance of one linear stationary term with the classical cubic
is zero by integration by parts since the expected derivative of
the invariant cubic would be an invariant color vector. This uses
simplicity even when an invariant symmetric cubic exists.

In the two-moment exponential norms of [the history](history.md)
the inherited factors after a common $C_j$ are
$$
 L^{-1},\quad L^{-2},\quad L^{-4},\quad L^{-2},\quad
 L^{-1}+Lq_{f,s+1},\quad L^{-3},\quad L^{-1}.
$$
The first three are the flat zero-reading tree and its two curl
orders, using $L^3(L^{-3/2})^2 L^{-2k}$ at order $k>0$.
The last four are four and two slots of $W$, then four and two
of $V$. The unmarked four-slot bound uses $L^{5/2}L^{-9/2}$,
the marked one $L^3 L^{-6}$. In the unmarked two-slot row
subtract the first stencil of size $C_j q_{f,s+1}$ times the norm
by the incoming wave zero. Its cost is $C_j L$ before the next
wave adjustment. The remainder uses both zeros of [the step](step.md).
For each marked two-slot zero use the difference estimate above.
Fix the inherited bounds below $1/4$ before the delays.
The generated terms use only earlier bounds, the two differentiated
inverses, or the fixed-ratio slice gap. Their exponential rate may
decrease. Require $2 C_0 c'\le L c$ on inherited terms with $C_0$
the projection distortion on at most six arguments and $c,c'$ the
incoming and outgoing rates. Applying the finite successive recovery
of the history to these seven rows, with the last four multiplied
by $x_s\le x_{s+1}$, gives $C'_j$ on the tree and $C'_j/x_s$ on
$W_s,V_s,\zeta_s,\alpha_s$. On the finite mesh the difference
in a smaller rate is at most $e^{-n_s^{2/3}}$ by induction. The
one-step error is bounded by $C'_j$ times the incoming difference
plus $C'_j(e^{-c'_j n_s}+e^{-n_s^{3/4}})$, and the incoming
exponent is multiplied by $L^{2/3}$.

## Comparison errors

Realize the retained arrays with the short lifts, common comparison
ball, signed masks and wave resets of [the step](step.md). Let
$\widetilde\lambda_s$ be the exact normalized multiplier in this
placement, $R_s$ the positive-degree regular remainder after the
unmarked subtraction, $G_s$ that of the normalized mark after
subtracting the tree and marked comparison and removing the
nonconstant closed scalar $\Sigma_s$. With $g=x_{s+1}^{-1/2}$
the estimates in the above norms are
$$
\begin{aligned}
 \|\Sigma_s\|&\le C_j L^{-1}\|\Sigma_{s+1}\|+p_s g^2,\\
 \|R_s\|+h_s^2|z_s-\zeta_s|&\le C_j L^{-1}\|R_{s+1}\|+p_s g^3,\\
 \|G_s\|+|\widetilde\lambda_s-1-\alpha_s|
 &\le C_j L^{-1}\|G_{s+1}\|+p_s\|R_{s+1}\|+p_sg^3 .
\end{aligned}
$$
Here $p_s$ includes the delayed powers of $1+b_{s+1}+S_{x_{s+1}}$.
For the first row subtract **each** short closed value
$\chi f=c+\chi(f-c)-(1-\chi)c$, $c=f(1)$. The number cancels in
connected coefficients. The missed part requires a flag which pays
even for undoing a temporary weight $g^4$ on the single marked
entry. The derivative at identity of $f$ vanishes by color.
The inherited power is $L^3L^{-4}$. To feed a positive slot
it needs a partner of cost $p_s g$ after the flat open exponential
is taken out. This proves the first row and its contribution to the
third. A charged mark cannot close alone.

For the next rows remove the flat open exponential before the
cumulant, leaving the same marginal on the other variables.
Use the mixed conditional mean before summing tag windows. Through
two weak powers the remaining Gaussian coefficients are precisely
the stationary jets, the flat contractions in $W_s,V_s$ and the
wave derivatives above. The mixed term uses both lists at the raw
end. Taylor terms beyond them and an extra weak power on a
correction cost $p_sg^3$ by [the two cumulants](step.md) and
[the order-two comparison §§2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_window_match_dec25.md).
Their constants involve only finitely many color components.
Winding, truncation at a fixed fraction of $b_s$, failed tests
and the two signed changes of support obey this bound after delay.
For the homogeneous unmarked error apply the two short zeros with
both copies of the reset. The reading costs $C_j/h_{s+1}^2$
and its stencil $C_j h_{s+1}^2$ before lowering the weight.
For the marked error use the zero reading and the child sum.
One joining hit with $R_{s+1}$ or the resulting wave difference
costs at most $p_s$ times the incoming norm. Restoring the reading
uses the bounded flat matching pair and divisor at least $1/2$,
and $\alpha_s V_s$ costs $p_sg^4$.

Choose the three inherited coefficients below $1/4$. At zero
initial errors the bounds in succession are $p_s/x_s$,
$x_s^{-11/8}$ and $x_s^{-5/4}$, using a decreasing majorant
for the first quotient and $p_s\le x_s^{1/16}$ after delay.
Also $|\log\widetilde\lambda_s-\alpha_s|\le C x_s^{-5/4}$.
To compare placements apply the **same** antiperiodic test
at opposite momenta $\pm(\pi/n_s)(1,1,1,1)$ to the exact uniform
derivative before division. At each endpoint the short reading
differs by $C'_j/n_s$ by the first moment. The comparison remainder
and long correction cost $C'_j/x_s$ after increasing constants.
In the original placement the long, exceptional and higher-slot
part of the unit column satisfies
$r_s\le r_{s+1}/2+p_s x_s^{-1/2}$, $r_N=0$. Its zero readings use
the one-child improvement, and the short two-slot term stays
short with at most two slots except for a tail, flag, extra
vertex or wave change. Take the ratio of the two endpoint
identities for the undivided derivative. Thus the difference
of sums of log multipliers from $i$ to $t$ costs
$C((1+\log x_i)^{1/100}/n_i+x_i^{-1/4})$. In particular the
endpoint test error is incurred twice, never once per level.

## One open adjoint line

Use the [pole calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_window_pole_dec25.md)
and [gauge expansion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_window_gauge_dec25.md).
On the auxiliary antiperiodic mesh write the annihilators of the
quadratic ket, after conjugation and an overall sign, as
$M X+N C^{-1} X^\dagger$. Anticommuting through one earlier $X$
to the filled bra gives $MK=N$ for the centered two-source
coefficient $KC^{-1}$ divided by the empty line. At flat field
$M_0=-D_H^\dagger$, $N_0=1-D_H^\dagger$ for the free overlap on
the history projection $H$. Only near the origin set
$\mathcal D=N_0^{-1}M_0$. For exponent insertion $-\mu X^TCBX/2$
use, successively, $B=1,\mathrm{chir},i\gamma_0\mathrm{chir}/2$.
The last is the multiple of the time component in
[the axial calculation §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_running_witness_dec25.md).
It tests the same multiplier. Conjugation adds $\mu NB$ to $M$
for the raw pair and the transferred insertion has the same
constant by its reading. Hence
$$
 \mathcal D(p,0)=i\slashed p/2+O(|p|^2),\qquad
 \partial_\mu\mathcal D(p,0)=B+O(|p|).
$$
Here $\slashed p$ is Clifford multiplication by momentum, and
$\mu$ in a derivative in this section is the insertion parameter.
For a change $\delta K$ use at zero momentum and parameter
$$
 R=-\mathcal D\,\delta K\,\mathcal D,\qquad
 \mathcal P_B=\frac1{4d}\operatorname{Re}\operatorname{Tr}
 \left(B^{-1}\partial_\mu R+2i\gamma_0\partial_{p_0}R\right).
$$
The constant inverse change at zero insertion vanishes by the
unmarked phase and pair flips. This test gives one on the unit
insertion. On $U K_0+K_0V+W$ with regular coefficients it gives
zero, since $R=-\mathcal D U-V\mathcal D-\mathcal D W\mathcal D$
gives the two traces of $U+V$ with opposite signs. This includes
the external wave. For the local perturbation $W_s+\mu V_s$ the
quotient cancels the direct pairing of the two external letters.
They attach to distinct slots, and the two inverse factors remove
their poles. In degree four one inner pair remains. Its differentiated
bound $C'_j(1+|k|^{-2})$ has normalized sum at most $C'_j r^2$
on a dyadic shell of small radius $r$, since each occupied shell
has at most $C(nr)^4$ modes on side $n$. This proves
$|P_s^{\rm loc}|\le C'_j/x_s$ for this test, through removal
of the auxiliary mesh.

Let $J_s^B(d_*)$ denote this test of the quadratic gauge order
on $|k_3|>d_*$ with completed covariance
$(d_1^\dagger H_g d_1+d_0d_0^\dagger)^{-1}$, where $H_g$ is the
stationary curvature metric and $d_0,d_1$ are the lattice gradient
and curl. For $q=p+k$ expand $MK=N$ by link degree. The normalized
empty-line derivative vanishes by color, and the second empty-line
term cancels. The inverse variation before the gauge contraction is
$$
 N_0(p)^{-1}\left\{M_2-N_2\mathcal D(p)
 -M_1(p,q)M_0(q)^{-1}
         [M_1(q,p)-N_1(q,p)\mathcal D(p)]\right\}.
$$
Only $M_0(q)$ is inverted at inner momenta. For a Wilson orthonormal
color basis $(e_i)^a$ set $T_i=-i\,\operatorname{ad}(e_i)$, with
the imaginary unit in front of the adjoint action. The site gauge
identity in direction $\nu$ gives
$$
 (1-e^{iu})M_{1,\nu}(p+ue_\nu,p)
 = iT_i M_0(p)-M_0(p+ue_\nu)iT_i .
$$
The vertex at zero is $i\gamma_\nu T_i/2$. Invariance makes the
color contraction scalar. Taking its color trace and using the
[trace index](history.md) gives
$$
 \sum_{\substack{i\\\mathrm{Wilson\ orthonormal\ colors}}}T_i^2
      =\mathcal C\,1_d,\qquad \mathcal C=2lh^\vee/\ell_L.
$$
There is one open line, with no Pfaffian half on it.

For $r=|k|$, $\omega=k/r$ the covariance is $1/r^2$ times the
identity up to $O_j(r^{-1})$. Only a derivative of the inner
inverse can give $r^{-4}$ in the full contraction. After removing
$r^{-2}$ from this derivative the momentum matrix and three
insertion matrices are
$$
 Y=-2i(\gamma_0-2\omega_0\slashed\omega),\qquad
 4\slashed\omega B\slashed\omega
 =4,\quad -4\,\mathrm{chir},\quad -Y\,\mathrm{chir}
$$
in the displayed order of insertions. The paired minus sign and
the two vertices give $\mathcal C/4$ times the Clifford sandwich.
That sandwich, summed over the four Euclidean axes, multiplies
$1,\mathrm{chir},Y,Y\mathrm{chir}$ respectively by $4,-4,-2,2$.
Including the kinetic term of the trace gives the three weights
per $\mathcal C$,
$$
 4-2+4\omega_0^2,\qquad 4-2+4\omega_0^2,\qquad
 (2-4\omega_0^2)-2+4\omega_0^2=0 .
$$
The error is bounded by $C'_j r^{-3}$ in a small ball and by
$C'_j$ outside. The shell fraction lost to the cut is at most
$C d_*/r$ above $d_*$. The spherical mean of $\omega_0^2$ is
$1/4$ by permutations. Thus for either mass insertion
$$
 \left|J_s^B(d_*)-\frac{3\mathcal C}{8\pi^2}\log(1/d_*)\right|
     +|J_s^{\rm a}(d_*)|\le C'_j,\qquad
 \frac{3\mathcal C\,2\pi^2}{(2\pi)^4}=\frac{3\mathcal C}{8\pi^2}.
$$
In the defining octet calculation $l=3,\ h^\vee=3,\ \ell_L=1$
give $\mathcal C=18$ and $27/(4\pi^2)$.

## Elimination with the same cut

Use [the two eliminations §§1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_window_step_dec25.md)
on the character cells with third-coordinate distance greater than
$L d_*$ from zero. In fine tree gauge with fine fluctuation $u$,
classical Hessian $K_f$, output $B_c$, linear average $Q_r$ and
stiffness $\alpha$, the joint action is
$$
 \big(\langle u,K_fu\rangle+\alpha\|B_c-Q_r u\|^2+
                                   \|d_c^\dagger B_c\|^2\big)/2.
$$
Conditioning on $B_c$ produces the stationary lift and slice
inverse used above. Alternatively decompose $u=v+d_f\phi$ with $v$
transverse and $\phi$ determined by the tree and its root values
$f$. The map from $(B_c,f)$ to
$(B_c-Q_r v-d_c f,d_c^\dagger B_c)$ is invertible on these cells
by the coarse Laplacian. Thus the transverse marginal is the fine
inverse on the transverse subspace. Complete by independent
longitudinal noise. A quadratic coordinate shift has zero mean by
color. Gauge changes at the ends have zero pole test.

Take the auxiliary period to infinity with the cut fixed first.
A varying external column leaves at most one pole because the
shifted momentum is separated from zero. The principal multiplier
squared is $L^{-1} h_L(p/L)^{2(j-1)}$ for the probability box
of [the history](history.md). The fine insertion parameter is
$\mu/L$. With fine momentum $p/L$ this gives exactly the unscaled
fine test in the soft limit along axis zero. Other aliases are
regular. Folded slabs away from zero cost $C'_j d_*$. On the
conditioned side the omitted modes cost at most
$C'_j\int_{|k_3|\le Ld_*}(1+|k|^{-2})\,d^4k$ by the slice gap
and the differentiated inner inverse. This tends to zero also for
the four-slot term. The two evaluations therefore give
$$
 \alpha_s=P_{s+1}^{\rm loc}-P_s^{\rm loc}+u_s^B/\beta_{s+1},
 \qquad
 u_s^B=\lim_{d_*\downarrow0}
          \left(J_{s+1}^B(d_*)-J_s^B(L d_*)\right).
$$

Use cut $M_{s,t}d_*$ at level $s$ throughout a finite interval
before removing it. The intermediate terms cancel, even at a
change of smoothing order. By the endpoint bound for $J$ and
[the running centers](history.md), the partial sums up to $t$
of $u_s^B-(c_{s+1}-c_s)$ for mass and of $u_s^{\rm a}$ cost
$C(1+\log x_t)^{1/100}$. The inverse coefficient increment is
$c_{s+1}-c_s+\Delta_s$ with $|\Delta_s|\le d_s$ and total
increment bounded by $C(1+\log x_s)^{1/100}$.
Partial summation against $1/\beta_{s+1}$ and the log Taylor
remainder cost $C(1+\log x_i)^{2/100}/x_i$. The remaining drift is
bounded by
$$
 C\sum_{\substack{s\ge i\\\mathrm{levels}}}
 \frac{(1+\log x_s)^{1/100}}{x_s S_{x_s}}
 \le C\frac{(1+\log x_i)^2}{S_{x_i}} .
$$
Indeed $x_s$ has positive minimum spacing and the integral with
$v=\log\log x$ has tail bounded by integrating
$\exp(-v^2+1.01v)$. The errors $C x_s^{-5/4}$ sum to $C x_i^{-1/4}$.
Together with the two endpoint comparisons this proves the stated
bound. For [the bare tangent](refit.md) it implies
$$
 a_N/b_N^{\,c}=\prod_{s=0}^{N-1}\lambda_s
 \le C\,\beta_N/\beta_0\le C(1+N)^2 ,
$$
since $x_{s+1}-x_s\le C(1+\log x_s)^{1/100}\le C\sqrt{x_s}$.
This is a bound at zero mass. The comparison of normalized
functional integrals at positive residual requires separate control.
