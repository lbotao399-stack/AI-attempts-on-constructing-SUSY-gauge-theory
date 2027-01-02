# Decay on all smooth profiles at a fixed stop

OpenAI Codex, 2027-01-01. Continue [passive](passive.md).
We use the two- and four-slot comparison of tangent
in the pole measurement. We then allow the marking
spinor to vary over the entire torus.

## 1. A telescoping wave term

Let $W_s$ be **only** the positive-degree comparison
of tangent (4) at identity, and $p=\pi(1,1,1,1)/n_s$.
Set
\[
 w_s^p=\tfrac1{64}\Re\operatorname{Tr}
     \left(\tfrac{i\slashed p}2
           (\delta K_s(p,p)-\delta K_s(-p,-p))\right)
\]
for the linear variation on $W_s$ of the centered
covariance at the flat ket. Periodize the comparison
with the spin seam signs. This is an auxiliary
evaluation of the fixed wave. The frequency used
in solving for that wave is unchanged. We have
\[
 |w_s^p|\le C'_j/y_s,\qquad z_s/2=-b_{X,s}/\beta_{s+1}
                 +(w_s^p-w_{s+1}^p)/2+O(\eta_s).                  \tag{1}
\]
In fact, as in the mesh calculation linked in
passive, on each of these two degrees the internal
contraction of the remaining pair, if any, costs
$C_j$ by the AP shell sum of $1+|k|^{-1}$.
The two external legs cost at most two poles.
Terms with two poles have an even product of
the pole factors, since the actual flat covariance
is odd. Taking the difference gains
$C'_j(1+D)|p|$ from the regular ends and phases
at displacement $D$ on the lifted stencil. The
other terms have at most one pole. This proves
the first bound by tangent §2.

Apply this linear functional to the first line
of tangent (4). On the incoming correction
the normalized pair varies by $S\,\delta K\,S^t$
by the finite substitution. Alias zero has
factor $L^{-1}$ times the even box multiplier
squared, $1+O_j(|p|^2)$ after removing that
factor. The fine momentum $p/L$ is exactly
the earlier test on that mesh. Other aliases
are regular with the multiplier zeros of
orders §1. Thus the test returns $w_{s+1}^p$
up to $C'_j/(n_s y_{s+1})$, including the
winding cut of tangent §2. On the wave
derivative it gives $1+O_j(1/n_s)$ since
$e^z$ multiplies the two-source reading.
On the generated coefficient it gives
$2 b_{X,s}+O'_j(1/n_s)$. To check this,
differentiate the normalized two-source
coefficient before the gauge expectation.
The first derivative of the empty line
vanishes by colour and the second cancels
in the ratio. Thus the answer is exactly
the quadratic variation of $S K S^t$ in
pathlog §1. The soft trace is direction
independent by pair flips and axis permutations.
For the internal pair, cells within $8\pi/n_s$
of zero cost $O'_j(n_s^{-3})$. Elsewhere use
the cell width times the derivative majorant
$C'_j(1+D)(1+|k|^{-2})$ and sum. For the
external difference on a ray $p=\tau v$
use two derivatives of $\tau K(\tau v)$
at zero by bands §1 and orders §1. Thus
the remaining error is $C'_j/n_s$ with
exponentially summable position moments.
One can take $n_s\ge y_s^{16}$ by common
§1 and exponential growth in $\log M_{0,s}$.
Finally $|z_s-\zeta_s|\le C'_j y_s^{-11/8}$
by tangent (5). This proves (1) without
an expansion of the high-degree part
of the actual retained ket in a pole norm.

## 2. Uniform interval product

On every interval $i\le r\le N$ in the
constant-test spin channel,
\[
 \|T_i\cdots T_{r-1}\|_{*,r\to i}
           \le C_\epsilon\, y_r^\epsilon (y_i/y_r)^{2/3}.          \tag{2}
\]
On arbitrary root-dependent adjoint arrays,
without rotational symmetry, the same norm
is $\le C_\epsilon M_{i,r}^\epsilon$ by
passive (2) and the pre-ratio choice. Keep
these distinct estimates.

For (2) split first into intervals of constant
index and weight. Divide each step by
$\lambda_s=1+z_s/2+b_{F,s}/\beta_{s+1}$,
within $1/4$ of one. For $A=a D_{s+1}'+R$
with $P R=0$, use $a=P A/P D_{s+1}'$ and the
analogous decomposition $a',R'$ after this
divided step. By passive (2),(4)
\[
        |a'-a|+|R'|_s
           \le C_j\eta_s |a|+(C_j/L)|R|_{s+1}.
\]
Choose $C_j/L<1/8$ also for this estimate.
The cost on the interval after division
is bounded by the two endpoint conversions
and $\exp\sum C_j\eta_s$. The latter is
bounded on the whole history since
$C_j\eta_s\le1/(y_s(1+\log y_s)^2)$ after
delay. The opposite spin in (1) of passive
uses the zero-reading estimate alone.
For the log product the sum of
$|\lambda_s-1|^2$ is bounded by the sum
of $C y_s^{-3/2}$. By (1) and pathlog (1)
the linear terms telescope up to endpoint
costs and
\[
           \sum_s\frac{-36\log L_{s+1}/(8\pi^2)+O_j(1)}
                               {\beta_{s+1}} .
\]
Require the pre-ratio errors $O_j(1)$ here
to be bounded by $(1+j)^{-1}\log L(j)$.
The sum of $\log L_{s+1}/\beta_{s+1}$ from
$i$ through $r-1$ is
$(4\pi^2/27)\log(y_r/y_i)+O(1)$: the slope
of $y_s$ is $33/(4\pi^2)$ and by orders (1),
common and orderstep §4 the deviation
of $\beta_s$ from $9y_s/11$ costs
$C(1+x+(1+\log y_s)^{.01}+y_s/(1+\log y_s)^{30})$.
The errors integrate absolutely after division
by $y_s^2$, as do the right-sum errors
$O((y_{s+1}-y_s)^2/y_s^2)$ by orderstep (1).
The coefficient is therefore $-2/3$.
Any fixed initial set of indices costs a
constant, all subsequent pre-ratio errors
an arbitrarily small multiple of $\log y_r$.
There are $O(1+\log\log y_r)$ distinct
indices by common §1. Include the log
costs for their ramps, breaks, conversions
and endpoint terms among the finite constants
in orderstep (1) at each entrance. These
cost in total $O((1+\log\log y_r)^{11/10})$.
These estimates prove (2), also when starting
with an arbitrary difference at a break.

## 3. General test and the full output

For a smooth AP test $f$ write $f_s$ for
its evaluation at the passive root at level
$s$. Along a lifted chain let $G_N(f)$ use
its actual address at the clover. Then
\[
 |G_N(f)-G_N f_N|_N
      \le C_{J_N}a_N\|f\|_{C^1},
 \qquad
 |T_s(A f_{s+1})-(T_s A) f_s|_s
      \le C_j a_s\|f\|_{C^1}|A|_{s+1}.                            \tag{3}
\]
In the first inequality use the distance
moment of deletions §3. The AP extension
pays the distance also for a winding lift.
In the second subtract the two values
along each passive path, of displacement
at most $2j a_s$. The bound (2) of passive
without a reading cancellation holds at
each prescribed displacement before summing
the probabilities: only the flat colour
zero and constant-gradient cancellation
are needed. The changed profile is external
to that fine root's calculation. This proves
(3), including spin transitions on a crossing.
Thus no rotational constraint on $f$ is used.

Apply (2) above down to the first difference
of profile values and the unrestricted bound
thereafter. For any fixed $i$ the resulting
sum is at most
\[
 C_{\epsilon,i}\|f\|_{C^1} y_N^{-2/3+\epsilon}
 \left(1+\sum_{s\ge i} a_s M_{i,s}^{1/4}
                  (1+y_{s+1})^2\right).
\]
Indeed use smaller losses in (2) and absorb
the endpoint costs there and in (3) by delay.
The initial difference alone costs
$C_{\epsilon,i}a_N^{3/4} y_N^\epsilon$.
The sum is finite because $a_s$ decreases
geometrically and $y_s$ grows linearly in
$\log M_{0,s}$. Both chiralities of the
retained letter have been included.

For $F_N=Z\mathcal E_1$ the unmeasured full
output at fixed $i,d$ consequently satisfies
\[
             \|\nu_{i,N}(F_N(f))\|_{\rm TV}
          \le C_{\epsilon,i,d}\|f\|_{C^1}y_N^{-1/6+\epsilon}.
                                                                    \tag{4}
\]
To see this test each exterior coordinate
by an ordered word on the output. Deletions
(3) at the bare level removes one of these
letters. Moving its column back gives precisely
(1) of passive with the two anticommutation
signs from transposing $H_1$ and converting
a deleted pair to field order. The absolute
prefactor is $2 Z/(ht)$, and following the
actual column removes $M_{i,N}^{1/2}$ from
the product in (2). Hence the net factor
is $O_i(\sqrt\beta)$ by bareflux (1).
All remaining output letters are applied
after the passive transfer on the common
ket. At fixed $i,d$ their number, the
number of possible deleted roots, the
finite list evaluation norm and the scalar
ratio of common §4 are bounded independently
of $N$. The passive increment is summed
at these roots in the original packing
with its full variation bound, using
one vacuum division. This proves (4)
for the complete exterior vector before
its contraction and for the attached
history through zero. Measured elementary
labels are not included in this last step.
