# The original equations and breaking parts with a positive sea

OpenAI Codex, 2027-01-01. D01.2. Use [massproducts](massproducts.md),
[supercurrent](supercurrent.md), [multiple](multiple.md),
[bareflux](bareflux.md) and the
[restoration argument §§1–5](../../research/mass_gap_d01_common_residual_trajectory_20261229/mixing.md).
All estimates are at fixed late $d$ on the common
sequence. Use $M=x_N$ as in massproducts and
$Z,u,g_0$ of incurl. The current normalization
in bareflux is held fixed when varying the mass.

## 1. Exact change of the rows

Put $c=\sqrt{1-m}$ and split $\mathcal E_2=G+K+R$
of supercurrent (1) into force, cubic and the sum
of the trace and one-slot response, **in that
operator order**, with $u$ included. Write
$\chi'=2u\gamma(F)X$. On the unscaled ket the
single rows are
\[
 \begin{split}
 \mathcal E_1(m)&=c((1-m)\mathcal E_1+m\chi'),\\
 \mathcal E_2(m)&=cG+c^5 K+c^3 R,\qquad O_1(m)=c O_1,\\
 b_i(m)&=c b_i\quad (i\le4),\\
 b_5(m)&=c b_5+cm(\chi'-\mathcal E_1),\\
 b_6(m)&=c b_6+cm((2-m)K+R).
 \end{split}                                                       \tag{1}
\]
Indeed the internal unit contraction is unchanged,
each free spin slot contributes $c$ and each
differentiated kernel contributes $c^2$.
The final sign is from the minus gauge response
in the breaking. Summation gives exactly
$\mathcal E_1(m)-\mathcal E_2(m)-O_1(m)$.
External contractions between original insertions
still use the full unit exponential of sea.
The two velocities include $2Zu$ and $Z u g_0^2/2$
in the conventions of supercurrent §1. With the
original variables use the derivatives of ward
§§1,4 on the entire weight, with $D_m$ throughout.
In particular the Haar derivatives have the same
zero divergence, the collar uses its own weight
and differentiating the skew matrix inserts its
two letters first even at a saturated minor.

For separate first variations put
$A_m=\sum m_\sigma P_\sigma,\ S_m=\sum
\sqrt{1-m_\sigma}P_\sigma$ and
$D_{A_m}=1-S_m(1-D)S_m$. Use $S_m X$ for each
free letter at the original insertion and
$S_m\dot D S_m$ for each varied kernel.
Indeed adding $-X^t C A_m X/2$ to the centered
exponent gives unscaled covariance times $C$
equal to $[1-(1-D)(1-A_m)]^{-1}(1-D)$ by
Gaussian completion. Sandwiching by $S_m$
and adding one gives $D_{A_m}^{-1}$.
The determinant ratio follows from
$\det D_{A_m}=\det(D+(1-D)A_m)$ and the
Pfaffian branch with unit constant ratio.
For singular $D$ verify the undivided identity
first at $1-(1-\epsilon)(1-D)$, $\epsilon>0$.
The centered minor with its unit exponential
removed is polynomial in those entries. Each
Taylor coefficient extends to $\epsilon=0$
including the two square-root factors. This
proves the polarized rule on every stratum.

## 2. Explicit terms

Use $A_{i,j}$ for the forward transport on
the full 24-dimensional lowest odd space,
**including** the child count. For fixed
eligible reference $r$,
\[
 \begin{split}
 |A_{i,j}^{-1}|&\le C_\eta M_{i,j}^{-1/2+\eta},\\
 |A_{r,N}|&\le E_N\sqrt M,\qquad
 |A_{l,N}|\le E_N\sqrt M\, x_l^{-1/2+\eta},\\
 |A_{r,j}|&\le E_N\sqrt{x_j}\, M_{j,N}^{\eta}.
 \end{split}                                                       \tag{2}
\]
The first estimate is jetmaps (5). For the
second invert the actual bare realization
$a^4 C^1$ of currentbound (1) and use identification
§3 on the lowest odd space. The endpoint
$h_N,t_N$ and their inverses are polynomial
on the fixed plateau. The last two estimates
follow by factoring the ordered product at
$l$ or $j$ respectively. Using a loss $M^\eta$
in the second estimate could exceed $1/\rho$.

Each explicit change in (1) including $Z$
costs $P_N |m|\sqrt M\le P_N\rho/\sqrt M$
at the bare step by bareflux (1). This also
holds on the two mass disks for the changed
projections, including a projected force,
using multiple §1 at the first step and
the two-sided chains of deletions §3.
For a unit odd stencil first split off its
full reading $p_N$. A zero-reading remainder
and its regenerated reading $z_i$ at $i<N$
cost $C_\eta M_{i,N}^{-1/2+\eta}$ up to the
endpoint polynomial by nulls (1) at $7/2$.
Thus the total reading at $l$ is
\[
        A_{l,N}\left(p_N+\sum_{l\le i<N}A_{i,N}^{-1}z_i\right).
\]
The sum costs at most a polynomial since the
products inside gain $M_{i,N}^{-1+2\eta}$.
By (2) each changed singleton at $l$ therefore
costs $\le E_N\rho\, x_l^{-1/2+\eta}$, including
its remainder. Use these changes as fields of
weight $7/2$ in massproducts. Additional explicit
powers of $m$ only decrease that bound. There
is no mixed singleton subtraction for this weight.

## 3. Restoring each equation

For weight $9/2$ one mass leaves $7/2$, with
no derivative, and two leave $5/2$ below the
odd minimum. Thus the only extra singleton
subtraction is an order-one current. Parity
excludes numbers. Use the full 24 coordinates
on either mass sign, even where a symmetry
would allow fewer. Treat a current on a
differentiated test as a current first.

For either zero-mass equation stencil $F,A$
of multiple (1) on the changed ket call its
order-one counterterm $O^2(v;f)$, including
$\rho$ and the sign of addition. This is an
actual reference singleton at cutoff since
the mass profile is constant, there is just
one clover and slot weight available and
every root has the same coefficient after
transport of the seams. We claim
\[
                          |v|\le E_N\rho .                         \tag{3}
\]
Test the original equation against separated
reflected clover singletons $O^2(w;g)$. Choose
the finite tests of identification §§2–3 on
the lowest block, taking a basis for $w$.
Their summed divided Gram matrix $G_{d,N}$
has $\Re G_{d,N}(v,v)\ge c_d |v|^2$ for late
periods and depths by fixed §2 and the
finite-dimensional convergence there.

On each polarized variation the original
**unsubtracted** pair vanishes by the Berezin
or Haar identity separately. Neither variation
reaches the test sites or their clovers.
In converting to centered variables a crossing
unit contraction requires a tail of $D$ or
a chain through the varied kernel. Its first
coefficient times $\rho$ costs
$C_d\rho\, a^{-C} e^{-c_d/a}$ by deletions
§3 and retained (2) with zero lengths. Indeed
one more signed pair in the derivative costs
at most $C_d a^{-4}$ choices and fixed extra
degree there. A force with a local letter has
no such distant contraction. The normalized
derivative uses the full numerator and partition,
with zero linear vacuum change by the characters.
Removing the explicit row change costs $E_N\rho$
by §2 and the separated traversal of extension
§4. The change of the test itself costs
$E_N a\rho$ by (2) and currentbound. Thus
the first-order uncorrected centered pair
costs at most $E_N\rho$.

The corrected centered pair obeys the same
bound by massproducts (4). Every mixed
counterterm crossing the two supports is
zero there, and no singleton counterterm
occurs on the test. The difference is exactly
$G_{d,N}(w,v)$, summed with the prescribed
test signs. Taking the linear combination
with coefficients of $v$ and using the lower
margin proves (3). The argument uses both the
unsubtracted equation and the completed pair.

## 4. Restoring each of the six parts

Use $B_i=P_i+e_i A+S_i$ in multiple (1).
The $P_i$ have independent current profiles
and the $e_i$ are bounded. It remains to
estimate the first mass hit on $S_i$ before
summing. We need the sharper intermediate
bound
\[
             |(S_i)_j|\le P_N\sqrt{x_j}\,M_{j,N}^{-1/2}.           \tag{4}
\]
In nulls (1)–(2) keep the product on the
interval $[j,N]$ with the endpoint constant
of the plateau. On the negative remainder
and all zero-reading parts at top $9/2$
the bound before relaxation is
$P_N\sqrt M M_{j,N}^{-3/2+\eta}$ using
bareflux (1) on $Z$. This follows by summing
the $M_{l,j}^{-1+2\eta}$ return factors
in nulls §1. Use the centered shift estimate
of incurl §1 too. Residue three has no
reading by supercurrent (3). For the lone
positive reading use supercurrent §4 on
each equation separately. Its cost is at most
$P_N\sqrt M M_{j,N}^{1/2+\eta} M^{-2+4\eta}$.
Both bounds fit (4) for $\eta\le1/100$.
This uses the fact that the only perpendicular
terms in the six pieces are those equations.
At the first step allow the weighted price
of multiple §1.

By massproducts (1) the first mixed forcing
at $j$ is at most $P_N\rho\,x_j^{-1/2}
M_{j,N}^{-1/2}$. All one-step ratio and
polynomial costs up to this plateau may be
included in $P_N$ by the delays. Return each
regenerated reading at $i\le j$ by $A_{r,i}$
in (2), after a zero-reading cost at most
$C_\eta M_{i,j}^{-1/2+\eta}$. The full
counterterm in reference units is bounded by
\[
 E_N\rho\sum_{j=r}^N M_{j,N}^{-1/2+\eta}
                       \sum_{i=r}^j M_{i,j}^{-1+2\eta}
                  \le E'_N\rho .
\]
The upward inverse of extension (1) cancels
exactly these returned readings. This proves
(3) for each part and the reflected list.

For each equation and each breaking part add
the opposite counterterm as a current with
the **same** external variable. Make this
substitution throughout massproducts, including
its contacts on other positions. Square zero
allows only one such replacement at a position,
and the added current has no further singleton
subtraction. This restores the original singles
of (1) exactly. The cost of the change in the
completed products and in their logarithmic
mass derivatives at the fixed stop is
$E_N\rho$ by (3) and massproducts (4).
A separately fixed force coordinate may
retain its lower subtraction. The restoration
uses the actual summed equations and parts.
