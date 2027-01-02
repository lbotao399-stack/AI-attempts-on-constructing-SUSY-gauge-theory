# Absolute octet moments before integrating the retained field

OpenAI Codex, 2027-01-01. C15. For the undivided argument compare the
[translation](../../research/overlap_adjoint_20261205/overlap_growing_pins_translation_dec24.md),
[maximum](../../research/overlap_adjoint_20261205/overlap_growing_pins_integral_dec24.md),
[paths](../../research/overlap_adjoint_20261205/overlap_growing_pins_paths_dec24.md)
and [profiles](../../research/overlap_adjoint_20261205/overlap_full_activities_profiles_dec24.md)
at the baseline. Here we only need two fixed widths. Constants below
can be chosen jointly for both widths. No compact frame for comparing
two different physical scales is assumed.

## 1. The two measures

Use the sequence and admissible mass interval $0\le m\le1$ of
[reentry §1](reentry.md), all sides and $\beta$ sufficiently large.
Let $d\mu=G_\beta\,dU$, $b=3,9$, $c_b=(1-1/b)/2$, $t_b=1/(b c_b)$,
\[
 L_b=D_m+t_b Q_b^T Q_b,\qquad T_b=c_b^{16V_b}\operatorname{Pf}(CL_b).
\]
In this note $T_b$ is a scalar, distinct from the mean map in
[block](block.md). At fixed links take the integral $\mathcal P$
with the exact kernels and with left linear tags at all earlier
widths, up to but excluding integration of the last $\chi_b$.
Include the kernel constants. Its value at zero tags and zero
retained field is $T_b$. For the list $\theta$ of tag and retained
slots, unscaled radii $r_u\ge0$ and subsets in their inherited order,
we prove
\[
 \sum_J \prod_{u\in J}r_u\int |[\theta_J]\mathcal P|\,d\mu
             \le e^{C_0\sum_u r_u^2}\int T_b\,d\mu .                 \tag{1}
\]
By the triangle inequality this controls total variation after
any gauge pushforward and allows bounded gauge factors of size one.
The final partition function is instead
$Z_m=\int\operatorname{Pf}(CD_m)\,d\mu$. The operations for that
normalization are in §6.

## 2. Comparison with extra diagonal entries

A spin pair is $(1,2)$ or $(3,4)$ at one colour and site, with
the two signs specified by $C$. There are sixteen pairs per site.
Let $P$ be any nonnegative diagonal constant on pairs, fixed
independently of the links. For a site set $M$ write $P_M$ for its
projection and put
\[
 A_M=C(L_b+P+P_M),\quad p_M=\operatorname{Pf} A_M,\quad
 \mathcal Z_M(\eta)=\int d\lambda\,
                  e^{\lambda^TA_M\lambda/2+\eta^T\lambda}.
\]
The two real symmetries of reentry §1 are preserved by these
additions. At $m>0$ the real part before multiplication by $C$
is at least $m$. Continuation from identity gives $p_M>0$.
Adding a nonnegative pair diagonal $H$ increases the Pfaffian
weakly since its logarithmic derivative is
$\frac12\Re\operatorname{Tr}[(L_b+P+P_M)^{-1}H]\ge0$.
Pass to $m=0$ by continuity before division. The integral of
$p_\varnothing$ is positive by the neighbourhood of the free AP
configuration, also at mass zero.

There is a fixed $\tau>0$ and a set $B$ depending only on rough
faces $s(U_p)\ge\tau$ such that
\[
 \Re(L_b+P_B)\ge\delta>0,\qquad
 \left|G_{uv}\right|\le K e^{-\kappa d(u,v)},\qquad
 G=(A_M+\Delta)^{-1},\quad\Delta=CP_B .                            \tag{2}
\]
Each site in $B$ has a rough witness at distance at most $l_0$
for a fixed $l_0$. To prove this, use reentry §4 at free links.
The lower bound on $\Re L_b$ there is
$\mu_b=\min(t_b,4\sin^2(\pi/(2b))/32)$ by the cell Neumann
inequality on the complement of the cell constants. Locate
the seams on cell boundaries. Average compressions to translates
of a cube of side $l$. The error is at most $C/l$ by the row
and column first moments, uniformly bounded by finite §2 and
the range of $Q_b$. Choose $l$ for error below $\mu_b/8$.
Replace $D_m$ for comparison on a cube by the finite §2 polynomial
with error below $\mu_b/16$. Enlarge the cube by its range plus
$8b$ in each direction and take periods above four enlarged sides.
If every face there passes the test, a tree gauge and a local
move of the AP signs make each internal link within
$C(l,b,\text{range})\sqrt\tau$ of identity. Moving a seam
multiplies the corresponding transports by the same endpoint
signs. For the block projections this follows by writing each
entry as its two tree paths, with the signs at the root cancelling.
The finite polynomial and the paths have bounded derivatives
on this finite array. Choose $\tau$ so that their compression
changes by at most $\mu_b/8$. This gives real part at least
$3\mu_b/4$ on the cube. Put all sites of every failed cube in
$B$. On such a cube the unaltered compression is accretive,
and $P_B$ adds one. Reassemble the average to get (2) with
$\delta=\mu_b/2$. For the inverse conjugate by
$e^{\kappa d(\cdot,v)}$. The entire diagonal addition commutes.
Choose $\kappa$ so that the row and column sums of changes in the
other blocks, bounded by their exponential moments times
$O(\kappa)$, are below $\delta/2$. Inverting and undoing the
weight gives (2) with $K=2/\delta$.

## 3. Two undivided comparisons

Translate $\lambda$ to $\psi+G\eta$. The new linear column is
$(1-A_MG)\eta$, giving
\[
 \mathcal Z_M(\eta)=
  e^{\eta^T(G+G\Delta G)\eta/2}\mathcal Z_M(\Delta G\eta).           \tag{3}
\]
For any insertion supported on sites $Y$, a single coordinate
monomial integral in $\mathcal Z_M$ has modulus at most
$2^{16|Y|}p_{M\cup Y}$. Indeed at positive mass add
$CP_{Y\setminus M}$ and undo it by a negative quadratic
exponential with at most that many terms of modulus one.
For $v$ supported on $Y$ and $x=(L_b+P+P_{M\cup Y})^{-1}v$,
$\|P_Yx\|^2\le\Re\langle x,v\rangle\le\|P_Yx\|\|v\|$.
Hence every compressed inverse Pfaffian minor is bounded by one,
by squaring the Pfaffian. Repeated slots vanish. Both undivided
sides extend to zero mass.

Thus for $n$ distinct input slots $J$ there are nonnegative
field-independent numbers $h_J(Y)$ with
\[
 |[\eta_J]\mathcal Z_M|
 \le\sum_Y h_J(Y)\mathbf1_{Y\subset B}p_{M\cup Y},\qquad
 \sum_Y h_J(Y) A^{|Y|}\le (C_2+C_3 A)^n,\quad A\ge1 .              \tag{4}
\]
In (3) bound the Pfaffian on the complement of the translated
slots by $C_2$ per slot using
$C_2^2=\delta^{-1}+\delta^{-2}$. In each minor of the translation
sum over injections to output slots. Keep the indicator for their
image sites. Charge $2^{16} A$ per translated slot and sum each
column of the fixed bound (2), now dropping injectivity. This
defines $C_3$ and gives (4) by the binomial theorem. The empty
image alone costs at most $C_2^n$.

For admitted $U,Z$ agreeing off a fixed mask $\mathcal M$ of
$k$ links, there is a deterministic entry bound on
$E=A_M(U)-A_M(Z)$ of total sum $\le C k$. On $|z-4|=7/2$
the two resolvents of the Hermitian Wilson matrices have norm
at most five by finite §2. Conjugation as in (2) bounds each
kernel by $Ce^{-c d}$ using only the nearest-neighbour hops.
The resolvent identity for the positive projector thus bounds
the difference by $C\sum_{e\in\mathcal M}
e^{-c(d(u,e)+d(v,e))}$ with distance to the nearer endpoint.
Each affected tree projection is confined to one of at most
$k$ cells, of bounded size. This gives the claimed sum with
no interpolation through other gauge fields. Insert
$\exp(\lambda^TE\lambda/2)$ at $Z$, expand over ordered pairs
$s<t$ with the exponential factorial and apply (4). Then
\[
 p_M(U)\le\sum_Y h_{\mathcal M}(Y)\mathbf1_{Y\subset B(Z)}
 p_{M\cup Y}(Z),\qquad
 \sum_Y h_{\mathcal M}(Y)A^{|Y|}
          \le \exp[C k(C_2+C_3 A)^2].                              \tag{5}
\]
For adding a site $z\notin M$ at the same links replace $E$
by $CP_{\{z\}}$. The sixteen disjoint charge pairs give the
same comparison with weights $h_z$, satisfying
$h_z(\varnothing)\le(1+C_2^2)^{16}$ and total weighted bound
$[1+(C_2+C_3 A)^2]^{16}$. These constants are independent of
the background diagonal $P$.

## 4. Removing the extra entries on average

Use $D(U_f)$ for the collar margin from
[replacement §1](replacement.md), and fix $0<c\le1/2$. Put
\[
 I(M,F)=\int p_M\prod_{f\in F}
    \left(\mathbf1_{s(U_f)\ge\tau}e^{c/D(U_f)}\right)\,d\mu,\quad
 I_0=I(\varnothing,\varnothing),\quad A=4(1+C_2^2)^{16}.
\]
Take the maximum $\rho$ of
$I(M,F)e^{\gamma\beta|F|}/(I_0 A^{|M|})$ over site and face sets.
It is finite by replacement §5 and at least one.

For a nonempty $F$ at the maximum take the masks for one fixed
face of $F$ in replacement §§2–5. Only the geometric portion
there is used. The list count at size $k$ is $\le e^{C_\tau k}$.
For one mask the incident energy is $\ge c_\tau k$, its new
energy on the product balls is at most $5/8$ of its old value,
all new incident collars are uniformly positive, and the balls
have volume $\ge e^{-C_\tau k}$. Compare on these balls by (5),
dropping the image indicators. All the original incident collar
factors including their test exponentials cost $e^{C k}$.
Consequently the old masked integrand with its incident tests
is bounded by
\[
 e^{-\beta c_\tau k/16+C_\tau k}\sum_Y h_{\mathcal M}(Y)
       \int p_{M\cup Y}(Z)
       \prod_{p\text{ incident}} W_\beta(Z_p)\,dZ_\mathcal M .
\]
Here the same incident gauge product on the old side was included.
The new integral is extended by positivity. Sum over all masks,
integrate the old mask at cost one and restore the exterior,
including all exterior tests. At most $6k$ tests were lost.
In units of the normalized maximum the resulting upper bound is
\[
 \rho\sum_{k\ge1}
 e^{k[-\beta c_\tau/16+C'_\tau+C(C_2+C_3 A)^2+6\gamma\beta]}
 <\rho/2
\]
for $\gamma<c_\tau/192$ and large $\beta$.

If $F$ is empty and $z\in M$, use the last comparison in §3
starting from $M\setminus\{z\}$. The empty image costs $\rho/4$.
For every nonempty image its first site has at most $C(l_0)$
possible witness faces. Keep just one such test by summing
over these choices. The remaining bound is
$\rho C(l_0)e^{-\gamma\beta}[1+(C_2+C_3 A)^2]^{16}/A<\rho/4$.
These contradictions show that
\[
 I(M,F)\le I_0 A^{|M|}e^{-\gamma\beta|F|}.                           \tag{6}
\]
In particular for any prescribed $q$ different charge pairs
$S$ over sites $Y$, requiring $Y\subset B$ with extra diagonal
$P_S$ on these pairs costs $\le I_0 e^{-\gamma'\beta q}$
for some $\gamma'>0$. Dominate by $P_Y$ by monotonicity.
Greedy selection gives $\ge q/C'$ disjoint witness neighbourhoods
because each site has only sixteen pairs. The choices of faces
and $A^{|Y|}$ cost at most a constant per pair, absorbed by (6).

## 5. Open paths and the square sum

First take only original tags and retained slots, with
$\theta=(\eta,\chi_b)$, $P=0$, $M=\varnothing$. Put
$F=\binom{1}{-b^{-1/2}C_b Q_b/c_b}$, meaning the vertical
stack of the two displayed matrices, and
$B_0=\operatorname{diag}(0,C_b/c_b)$.
By expanding the last square in block §2,
$\mathcal P=c_b^{16V_b}e^{\theta^TB_0\theta/2}
\mathcal Z_\varnothing(F^T\theta)$. Write $I$ for restriction to
$B$, and $C_B$ for the restricted charge. Insert
\[
 1=(\operatorname{Pf} C_B)^{-1}\int dy\,
                 e^{(y-I\lambda)^TC_B(y-I\lambda)/2}.
\]
The fine matrix becomes $A'=A_\varnothing+\Delta$ and the
linear column is $F^T\theta+I^T C_B y$. Gaussian integration
now has prefactor $c_b^{16V_b}\operatorname{Pf}A'/\operatorname{Pf} C_B$
and exponent with skew matrix on $(\theta,y)$ given by
\[
 \begin{pmatrix}K&V\\-V^T&W\end{pmatrix},
 \quad K=B_0+FGF^T,\quad V=FGI^TC_B,\quad
 W=C_B-C_B I G I^T C_B .                                           \tag{7}
\]

In the coefficient on an even external set $J$ superpose the
charge edges on the matching of $J$ and all internal slots.
The paths starting at external vertices either go directly
to another external vertex or alternate through distinct
internal pairs, disjoint across all paths. For a fixed set
of these open paths let $S$ be all visited pairs. Sum **with
signs** the residual matchings on the unvisited internal slots
$\bar S$. Moving the paths first in traversal order gives a
common permutation sign, and this sum gives
$\operatorname{Pf} W_{\bar S}$. In fact
\[
 \frac{\operatorname{Pf}A'\operatorname{Pf} W_{\bar S}}
      {\operatorname{Pf}(C_B)_{\bar S}}
        =\operatorname{Pf}(A_\varnothing+CP_S).
\]
Insert the same auxiliary square just on $\bar S$ with the
right side as starting integral. This yields the left side
by the same completion. Both charge Pfaffians have modulus one.
This cancellation removes all internal cycles before estimation.

An internal matching edge in an open path cannot join two mates.
Thus each traversed matching entry uses $K,V,-V^T$ or $W-C_B$.
By (2) and the fixed cell ranges each has the deterministic
envelope $C e^{-\kappa' d(u,v)}$ on all possible slots, assigning
retained fields to their roots. For $q$ visited pairs (6) gives
the extra integrated factor $e^{-\gamma'\beta q}$ in units $I_0$.
After using it drop the disjointness conditions. For each prescribed
pairing of $J$ orient the paths by earlier ends, keep half the
distance exponent for the endpoints and sum the remaining kernels
along each path. Each intermediate choice costs at most the fixed
row sum $H$ of the half-exponent envelope, since its mate is forced
at the same site. The sum over lengths costs
$C\sum_{l\ge0}(H e^{-\gamma'\beta})^l\le 2C$. We obtain
\[
 \frac{\int |[\theta_J]\mathcal P|\,d\mu}{\int T_b\,d\mu}
 \le \sum_{\pi\text{ pairing of }J}
                 \prod_{(u,v)\in\pi} 2C e^{-\kappa' d(u,v)/2}.
\]
Indeed the common factor in the denominator is $c_b^{16V_b}I_0$.
Sum over the subsets of size $2l$ by summing over ordered tuples
and dividing by $(2l)!$, then allow repetitions on the right.
This gives the $l$th exponential term with argument
$C\sum_{u,v}r_u r_v e^{-\kappa'd(u,v)/2}$, bounded by a constant
times $\sum r_u^2$ by the row sums. Odd coefficients vanish.

For $b=9$ put $Q_9=Q' Q_3$. Completing the two kernels in $\chi_3$
gives conditional mean and negative ordered covariance
\[
 3^{-1/2}Q_3\lambda+\frac{\sqrt3}{4}Q'^T(\chi_9-Q_9\lambda/3),
 \qquad (1-Q'^T Q'/4) C_3^{-1}/3 .
\]
Indeed the precision before charge is $3+Q'^T Q'$ and the
projection squares to itself. The scalar kernel left after
integration is exactly $K_9$ of block §2. With intermediate tags
the mean shifts the original tags and supplies a bilinear with
$\chi_9$. The negative covariance supplies the left quadratic.
All three maps have bounded absolute row and column sums even
after componentwise suprema in the links, since they stay in
one width-nine cell. Thus the substituted square sum and absolute
exponent costs are bounded by $C\sum r_u^2$ using $2xy\le x^2+y^2$.
The same estimate for a final linear exponential proves (1) with
tags at every level.

## 6. Physical rows, equations and final integration

For each tag $p$ of radius $r_p$ take a list of tests $f_{p,h}$ on
widths $h=1,3,\ldots,b$ in powers of three. Use counting norm
and require
\[
 \sum_p r_p\left(\sum_{h\le b}(ah)^4\|f_{p,h}\|_2^2\right)^{1/2}
       \le R
\]
on componentwise envelopes, separately for ordinary and equation
lists. Ordinary rows are $\sum_h(ah)^{5/2}f_{p,h}^T\chi_h$,
$\chi_1=\lambda$, with $1/\sqrt2$ included in the data for
the physical field of finite §2. Multilinearity bounds their
substituted square sum by $9aR^2$. For retained coordinates with
square sum at most $S^2$ the cost of (1) becomes
$e^{C(S^2+aR^2)}$.

Take the stack $F$ of equation rows
$\sum_h (ah)^{3/2}\sqrt h\, f_{p,h}^T Q_h$ and insert
\[
  \exp\{\xi^T F D_m\lambda
                -\xi^T F D_m C^{-1}F^T\xi/2\}.
\]
For $s=C^{-1}F^T\xi$ substitute $\lambda+s$ and simultaneously
$\chi_h+h^{-1/2}Q_h s$ at the earlier integrations. Evaluate the
entire marked output including final tags at
$\chi_b+b^{-1/2}Q_b s$. The kernels are unchanged and
$s^T C D_m=-\xi^T F D_m$ cancels the linear term. The constant
of the shifted microscopic square and linear term is
$\xi^T F D_m C^{-1} F^T\xi/2$, cancelling the subtraction. Only
the mixed ordinary shifts remain. In equation-first order their
upper entries are
\[
  v_p^T C^{-1} v_q,\qquad v_p=\sum_{h\le b}(ah)^2 Q_h^T f_{p,h}.
\]
The absolute exponent costs at most $3R^2$ by coisometry and
Cauchy–Schwarz over widths. For spectator words substitute the
same shifts, retaining their contact derivatives. The gauge
dependent changes are inside the gauge integral throughout.
This proves the translated estimate $e^{C(S^2+aR^2)+3R^2}$.
The inverse translation can cost $C a^{-1/2}R$ in counting norm.
The unshifted local coefficients use the radii of gas §4.

Final integration removes the translation by invariance. In units
of $Z_m$ the entire balanced part costs at most $e^{3R^2}$ even
at $m=0$ and excess equations vanish. For $m>0$ the remaining
ordinary exponent has absolute cost $\le C(a/m+a)R^2$ by the
block §2 noise matrix and $\|D_m^{-1}\|\le1/m$ applied to the
ordinary mean rows. This gives a uniform sum if $m\ge a$,
and geometric degree tails on doubling all radii. At zero mass
an excess of ordinary slots may saturate a kernel. The estimate
(1) for untranslated ordinary tags retains its own denominator.
Controlling that surplus in units $Z_m$ along a vanishing
physical mass sequence is a separate C14 problem.
