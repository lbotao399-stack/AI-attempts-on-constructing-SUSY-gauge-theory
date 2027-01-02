# Fixing the kinetic data

## Two readings at one physical scale

Use [the integrated step](step.md) on the simply connected
untwisted copy for each orbit of $F$ on simple ideals. These are
the local coupling coordinates of the folded prescription. They
are defined once, independently of the internal flux. The mass
measurement will instead be on the entire physical law. No
momentum eigenfunction on a twisted fundamental link is used.

For the color dimension $d$ of this ideal, let
$T_\mu=(i/2)P_+\gamma_\mu P_-$, $e=(1,1,1,1)$, and use the time
axis 0 in the following tests. Write $P_E(p)$ for the projected
two-excitation symbol of the regular logarithm at the identity
in particle-hole order. Average translates and tied lifts of
the full signed coefficients first. With $q_f=\pi/Q_s$ set

$$
 W^\chi_{q_f}(E)=\frac2d\operatorname{Tr}
 \left[(T_0^*\otimes 1)
 \frac{P_E(q_f e)-P_E(-q_f e)}{2q_f}\right].
$$

Indeed $\operatorname{tr} T_\mu^*T_\nu=\delta_{\mu\nu}/2$ in
the orthonormal spin frame, and a commuting color matrix is
scalar because an invariant complex subspace is an ideal in
the complex simple algebra. The [charge projection](frame.md)
excludes like types in the unmarked local kernel. At zero the
opposite block is spanned by the four $T_\mu$. Pair flips kill
its constant and signed rotations equate its four derivative
coefficients. Differentiating the two projections on the zero
block uses no unprojected constant when the identity
$P_E=(1-P)P_E P$ is differentiated. The derivative is therefore
$T_\mu$ times one scalar on color. The displayed normalization
returns just that scalar at zero frequency.

For a Wilson-unit color $X_0$ and $q_g=2\pi/Q_s$ put
$A_q(u,\mu)=\delta_{\mu1}X_0\sin(qu_0)/q$ and define the gauge
reading of a scalar function by
$G_q(f)=n_s^{-4}\partial_v^2 f(\exp(v A_q))|_{v=0}$.
There is no invariant color one-form on a simple adjoint.
Gauge invariance then annihilates gradients in either slot of
this Hessian. On affine potentials it pairs constant curls.
Reflections exclude different planes, permutations equate the
six equal-plane responses, and simplicity fixes the color form.
Thus no further local marginal tensor enters the unmarked fit.
At level zero the two physical momenta are exactly
$\pm\pi e$ and $\pm2\pi e_0$. All four spin signs are needed
for the first reading.

## Wave and both scalar shifts

Use the flat wave stencil $\mathcal D(p)=-(1-P(p))P_+P(p)$
with the outgoing projection. Its derivative at zero is
$-T_\mu$. If $F(z)$ denotes the regular correction before short
subtractions on varying the column by $e^{z/2}$, the bounds of
[normalization §§2–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_order_normalization_dec26.md)
give for $h=h_{s+1}$ and $|z|\le\varepsilon$

$$
\begin{aligned}
 \|\mathcal D\|_A&\le C_jh^2,& |W^\chi_{q_f}(\mathcal D)+1|&\le C_jq_f,\\
 |W^\chi_{q_f}(E)|&\le C_w h^{-2}\|E\|_A,&
 \|F(0)\|_A&\le C_jw_s/R,\\
 \|F(z)-F(0)-z\mathcal D\|_A&\le p_s\varepsilon|z| .
\end{aligned}
$$

For the first row use the free strip and sum differentiated
transport paths with their actual positions. The difference
quotient uses at most two moments. For the last bound the
short coefficient linear in $z$ at zero field is exactly the
stencil by the alias identity. Every remaining linear term has
a weak variation, an incoming correction, or the tail or seed
bound of [the step](step.md). At fixed masks these latter terms
are analytic in a small fixed-ratio disk by the two Gram gaps.
Cauchy turns their bounds into difference estimates with the
same seed or tail and a fixed-ratio constant. Quadratic terms
use $|z|^2\le\varepsilon |z|$. Constants from tracing colors
are included before choosing $R$ in the leading terms.

Set $\rho_z=32 C_w C_j w_s/(R h^2)$. Increase the delays so
$\rho_z<\varepsilon/2$ and
$C_jq_f,C_w p_s\varepsilon/h^2\le1/32$.
The map $z\mapsto z+W^\chi_{q_f}(F(z))$ is bounded by
$3\rho_z/32$ on this disk. On the half disk its derivative is
at most $3/16$ by Cauchy. Its fixed point gives exactly zero
wave reading and $h^2|z|+\|F(z)\|_A\le C_{j,\rm lead}w_s/R$
with the leading constant chosen before $R$. The map is
holomorphic in all admissible later couplings and real on
real data.

At the **next** short cutoff $m'=\lceil L(J_s)^{1/3}\rceil$
add two cancelling copies of the covariant signed derivative
stencil. Choose the short one to cancel the short derivative
and move the other to cover $m'$. Their fields and indicators
are identical. With $A m'\le L(J_s)$ the extra price is at
most $C_j e^{A m'}(q_f+e^{-A m'})\|F\|_A\le 2 C_j\|F\|_A$.
This leaves the full reading unchanged.

For a scalar term with indicator $\chi_i$ and $c_i=f_i(1)$,
write $\chi_i f_i=c_i+\chi_i(f_i-c_i)-(1-\chi_i)c_i$.
The last term attaches to an actual flag. For regular size
$\alpha\le C_jw_s/R$ subtract on each short lift half its
bilinear affine response evaluated on the two clovers of
[reset (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_occupied_reset_dec24.md).
Each clover has first variation the input curl by the four
signed orientations. The summed coefficient on common masks
is $d_{\rm loc}$, $|d_{\rm loc}|\le C_j\alpha/t_s^2$.
Decrease the extracted inverse coupling by $d_{\rm loc}$ and
subtract $d_{\rm loc}S_{\rm cl}$ in the remaining positive
logarithm. Here $S_{\rm cl}$ is the unit classical action with
the actual direct clip, squared metric row and both higher
corrections. The metric factors and direct row sum to one
at zero momentum. Thus response minus atom has zero affine
reading. Its regular price is at most
$C_j |d_{\rm loc}|t_s^2+C'_j|d_{\rm loc}|t_s^3$.
Every changed indicator retains its discrepancy in the packing.

For the new scalar remainder $E_1$ on a reserve $A_1>1$, remove
the constant part of the sine field at the root by a periodic
gauge. The jump in the lifted coordinates costs $C n_s/q_g$ at
distance at least $n_s/2-1$, allowed since $n_sq_g\ge2\pi$ and
the position order is at least two. Elsewhere the affine error
is bounded by $C q_g(1+d)^2$. With
$\kappa_q=G_q(S_{\rm cl})$ this gives

$$
 |G_{q_g}(E_1)|\le C_j t_s^{-2}
       (q_g+e^{-A_1m'})\|E_1\|_{A_1},\qquad
 \kappa_{q_g}\ge c_j>0,\qquad d_q=-G_{q_g}(E_1)/\kappa_{q_g}.
$$

The positivity uses the metric lower bound and
$2\sin^2(q/2)/q^2\ge2/\pi^2$ for $0<q\le\pi$.
Raise short atoms of $d_q S_{\rm cl}$ to cover $m'$ and add
this term to the correction with the same coupling shift $d_q$.
Again the cover increase is paid by $q_g+e^{-A_1m'}$.
These are all uses of the frequencies in the step. In particular
on the first plateau the proof needs no estimate $n_0\le b_s$.

The two short zeros and both full responses now vanish. Choosing
the leading ratios and then the fixed-ratio delays yields

$$
\begin{aligned}
 \Delta_s&=d_{\rm loc}-d_q,&
 |\Delta_s|&\le C_j w_s/(Rt_s^2)\le d_s,\\
 \|E_s\|+\|K_s\|&\le w_s/1000,&
 h_{s+1}^2|z_s|&\le C_j w_s/R,\\
 \beta_s&=\beta_{s+1}+u_{g,s}+u_{f,s}-\Delta_s,&
 |u_s-u_{s+1}|&\le C'_j(1+\log y)n_s^4 .
\end{aligned}
$$

Before imposing consistency the right side of the third line
is a proposal and the coupling mismatch stays explicit.
The last line concerns the **total** scalar. It counts $4n_s^4$
normalized likelihoods, $(3R^4+1)n_s^4$ non-tree links with
$d$ real coordinates, Haar factor
$(2\pi/\beta)^{d/2}j(0)$ per free link for chart density $j(0)$,
the flat inverse square-root precision determinant, and the
single comparison determinant. All have bounded log cost per
mode at fixed ratio apart from the displayed logarithm.
At zero field a tree change is a root-fixed gradient of
Jacobian one. Add the removed scalar rows once. The [bare
constant](step.md) is already in $u_N$.
Since $w_{s+1}\le w_s$ after delay, reentry into the next
$16w$ ball holds at every position.

## Simultaneous solution and physical reading

Put $r_s=x_s/Z(x_s)^{30}$ for the trial radii, using
[the real centers](history.md). On $|\beta_s-c_s|<3r_s$ all
the trial bands hold, with $\Delta_s$ holomorphic in later
coordinates only. In particular thresholds have not been
varied on a complex line. Require by delay
$400 d_s Z(x_{s+1})^{32}\le x_{s+1}-x_s$. Since
$(v/Z(v)^{30})'=Z(v)^{-30}(1-30/Z(v))$, integration gives

$$
 4d_s\le r_{s+1}-r_s,\qquad
 400 d_s/r_{s+1}\le Z(x_s)^{-1}-Z(x_{s+1})^{-1}.
$$

For $|\delta|<r_0/8$ use the map

$$
 \Phi_\delta(\beta)_t=c_t+\delta+
 \sum_{\substack{0\le s<t\\\mathrm{steps}}}\Delta_s(\beta).
$$

It maps the closed disks of radii $r_t$ into themselves by
$r_0/8+(r_t-r_0)/4\le r_t$. In a maximum-norm unit direction
use the complex line of radius $r_{s+1}$ in all later variables
of $\Delta_s$. The whole line disk lies in the larger trial
domain. Summing Cauchy bounds gives Lipschitz constant at most
$1/(400Z(x))$. Iteration gives the unique real-on-real
holomorphic solution there. Subtracting first the full equations
and then their constant shifts gives

$$
 \|\beta(\delta')-\beta(\delta)\|_\infty\le\tfrac{400}{399}|\delta'-\delta|,
 \qquad
 \|\beta(\delta')-\beta(\delta)-(\delta'-\delta)\mathbf 1\|_\infty
                    \le|\delta'-\delta|/399 .
$$

Consecutive subtraction gives the actual step above, with
$\beta_0=x_* = x+\delta$. The reference-line coefficient of
the complete held ket density near identity is

$$
 \langle\Psi_H,\mathcal H_0(U)\rangle=
 \exp[u_0-\beta_0 S_{\rm cl}(U)-S_{\rm loop}(U)-I_0(U)
                                  +(E_0)_\emptyset(U)].
$$

Every flag is absent there. Excitations, including those from
the graph, have zero projection on the reference line.
The stationary scalar $I_0$ and unscaled loop $S_{\rm loop}$
are fixed before the fit. Therefore

$$
 \frac{G_{q_g}(-\log\langle\Psi_H,\mathcal H_0\rangle
                              -S_{\rm loop}-I_0)}
      {G_{q_g}(S_{\rm cl})}=x_* .
$$

At identity the graph vanishes and the projected two-excitation
coefficient divided by this same line has the wave reading
zero. This is [the intrinsic reading (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md)
on the integral with the chosen column. In the original vacuum
evaluation every inserted gauge likelihood has integral one and
each auxiliary column preserves the filled-plus bra. Thus the
fit uses no replacement vacuum.

In the original variables the answer on an orbit is

$$
\begin{aligned}
 \beta_{\rm bare}&=\beta_N-2l\kappa>0,&
 \tfrac{398}{399}&\le\partial_\delta\beta_{\rm bare}
                                           \le\tfrac{400}{399},\\
 \left|\beta_t-\beta_i-\frac{3\mathcal C}{8\pi^2}
                       \log M_{i,t}\right|
 &\le C(1+(\log x_t)^{1/100})+
           \sum_{\substack{i\le s<t\\\mathrm{steps}}}d_s,\\
 \lim_{N\to\infty}\frac{g_0^{-2}}{\log(a_0/a_N)}
 &=\frac{3 h^\vee}{8\pi^2\ell_L}.
\end{aligned}
$$

For the limit divide by $\log M_{0,N}\ge N\log 3$ and use
the vanishing Cesàro mean of $d_s$. In particular the remainder
was controlled before solving and was not set to zero in the
running. All periods share the target and spacing sequence.
The same real parameters are used on every component class,
including classes whose empty coefficient vanishes.
The separate choice on a torus and the mass calibration are
given in [the refit](refit.md).
