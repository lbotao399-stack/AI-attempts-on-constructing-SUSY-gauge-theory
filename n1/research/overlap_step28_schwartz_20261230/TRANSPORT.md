# Correcting the five low readings

[Source map](CHANNELPLAN.md) · [Five tensors and tree pivot](CHANNEL.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md) · [Current direction](MIXING.md)

This is a conditional proof of the inverse recurrence, coefficient
fit and single-insertion bound on the charge-minus side of Step 25.
The relevant equations of
[Schedule breaking](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md)
are (4)–(11) and (16). All declarations are in
`ChargeLimit.Transport`. The five-vector uses the supremum norm on
`Channel.Read`. The proof has no assumption about commuting matrices,
positivity of the signed measure or boundedness of a reference
continuum current.

## Where the inputs enter

For a cutoff $N\ge1$ take complex normed spaces $E_s$ of marked
arrays, $0\le s\le N$. Let $P_s:E_s\to\mathbb C^5$ be readings,
$R_s:\mathbb C^5\to E_s$ the bare stencils and $T_s:E_{s+1}\to E_s$
the actual summed linear return. A level outside the interval is
irrelevant. In formulas for a single edge write $L=L_{s+1}$ for
`p.L s`, $H=H_s$, $B=B_s$ and $C=C_s=16B^3$. Thus the last edge
in a `Run` has index `a.n` and the cutoff is `a.n+1`.

The [input predicates](ChargeLimit/TransportTower.lean) are
`Frame` at each level and `Step` at each edge. In norm inequalities
for linear maps, use the pointwise bound for every vector.

* $P_sR_s=I$, $\|P_s\|,\|R_s\|\le A_s$ and $A_s\ge1$.
* $B\ge \max(A_s,A_{s+1})$, $1/2\le H\le2$ and
  $L\ge(4C)^{1000}$. A schedule with $j\ge1$ and exponent $1000j$
  suffices after including the displayed $C$ in the list of fixed
  pre-ratio constants [`schedule_ratio`](ChargeLimit/TransportRatio.lean).
* The **bare** columns satisfy
  \[
    \|\sqrt L\,T_sR_{s+1}\|\le A_s,\qquad
    \|\sqrt L\,P_sT_sR_{s+1}-H I\|\le B/L .
  \]
* If $P_{s+1}q=0$ then $\sqrt L\,\|T_s q\|\le (B/L)\|q\|$.

The optional [`Children.step`](ChargeLimit/TransportChildren.lean)
supplies `Step` from bounds before summing $L^4$ children. The
leading multiplier per child is $H/L^4$ after multiplication by
$\sqrt L$. The [Taylor hypothesis](ChargeLimit/TransportExpand.lean)
for a zero-reading input is an expansion
$\sum_{i=0}^2 L^{-i} f_i$ at each child with
$\|f_i\|\le (B/3)\|q\|L^{i-11/2}$. This shows precisely which
powers and counting factors suffice. Neither the estimates nor their
uniformity over the altered physical return are assumed by the
[finite tensor calculation](CHANNEL.md).

Two extra assumptions enter later. [`Raw`](ChargeLimit/TransportRaw.lean)
is a cutoff bound on each of the two equations. The
[`Current`](ChargeLimit/TransportNorm.lean) predicate is an inverse
bound on the separately transported physical two-current vector.

## Construct the sections before taking inverse sums

Start at $D_N=R_N$ and set
\[
 M_s=P_sT_sD_{s+1},\qquad D_s=T_sD_{s+1}M_s^{-1}.
\]
The total definition of `back` has a zero branch for a singular
matrix. [`Near.injective`](ChargeLimit/TransportNear.lean) and
[`Near.inverse`](ChargeLimit/TransportInverse.lean) exclude that
branch whenever the scalar approximation holds at price $C$.

The [induction](ChargeLimit/TransportFamily.lean) proves
\[
 \begin{gathered}
 P_sD_s=I,\quad \|D_s\|\le8 A_s,\quad T_sD_{s+1}=D_s M_s,\\
 \|\sqrt L M_s-H I\|\le C/L,\qquad \|M_s^{-1}\|\le4\sqrt L .
 \end{gathered}
\]
Indeed $D_{s+1}-R_{s+1}$ is in the kernel of $P_{s+1}$ and costs
at most $9A_{s+1}$. Thus the price of the scalar approximation is
at most $B+9A_s B A_{s+1}$ [`Step.near`](ChargeLimit/TransportSlow.lean).
The scaled image costs at most $A_s+9BA_{s+1}/L\le2A_s$.
The inverse bound gives the [next section](ChargeLimit/TransportSection.lean).
The constants used here and in reprojection below are paid by
[`cap`](ChargeLimit/TransportCap.lean).

## Exact identities on the finite interval

For $x\in E_N$ put $X_s=T_s\cdots T_{N-1}x$, $c_s=P_s X_s$,
$Q_s=X_s-D_sc_s$ and $z_s=P_sT_sQ_{s+1}$. The
[remainder and leakage](ChargeLimit/TransportLeak.lean) obey
\[
 c_s=M_sc_{s+1}+z_s,\qquad Q_s=T_sQ_{s+1}-D_sz_s.
\]
Adding the norms of $Q_s,z_s$ costs at most
$(1+A_s+8A_s^2)B L^{-3/2}\|Q_{s+1}\|$. This
[step estimate](ChargeLimit/TransportStep.lean) includes the
norm of the subtraction, even if the projection is oblique.

Write $M_{i:s}=M_i\cdots M_{s-1}$ and
$m_{i,s}=\prod_{i\le j<s} L_{j+1}$, with both empty products equal
to the identity of their respective monoids. In [`up`](ChargeLimit/TransportPath.lean)
the inverse at the finest edge acts last. Its
[product bound](ChargeLimit/TransportAmplify.lean) is
$\|M_{i:s}^{-1}\|\le m_{i,s}^{1/2+1/1000}$. Define
\[
 r_s(x)=\sum_{i<s}M_{i:s}^{-1}z_i,\qquad w(x)=P_Nx+r_N(x).
\]
Each is a [linear map](ChargeLimit/TransportPrefix.lean) of $x$.
By $r_{s+1}=M_s^{-1}(r_s+z_s)$ one has exactly
\[
 X_s=D_s(M_{s:N}w-r_s)+Q_s,\qquad
 T_s\cdots T_{N-1}(x-R_N w(x))=Q_s-D_s r_s .
\]
See [`Estimates.decompose` and `Estimates.cancel`](ChargeLimit/TransportCancel.lean).

Put $F_{s,N}=\prod_{s\le j<N}C_jL_{j+1}^{-3/2}$ and
$\ell_j=4C_j/L_{j+1}$. For $i<s$ the
[individual summand](ChargeLimit/TransportSummand.lean) costs
at most $F_{s,N}\|Q_N\|\prod_{i\le j<s}\ell_j$.
The [sum of these scalar products](ChargeLimit/TransportSum.lean)
satisfies $b_0=0$ and
$b_{s+1}=(1+b_s)\ell_s\le1/2$, since $\ell_s\le1/3$.
Thus
\[
 \|Q_s-D_sr_s\|\le (1+4A_s)F_{s,N}\|Q_N\|.
\]
The [finest-edge estimate](ChargeLimit/TransportPrice.lean) is
$C_{N-1}\ell_{N-1}\le L_N^{-9/10}/100$. If
$\|Q_N\|=\|x-R_NP_Nx\|\le C_{N-1}$, then
[`Estimates.absolute`](ChargeLimit/TransportFinest.lean) gives
\[
 \|w(x)-P_Nx\|\le\sum_{i<N}\|M_{i:N}^{-1}z_i\|
 \le \tfrac{3}{200} L_N^{-9/10}.
\]

## A single coefficient choice for every probe

Use $x,y$ for the rescaled Dirac and gauge equation rows. Suppose
the last initial bound holds for both and $P_Nx,P_Ny$ are within
$\epsilon$ of the respective [tree readings](ChargeLimit/ChannelTrees.lean).
Put $u=w(x)$, $v=w(y)$,
$d=3L_N^{-9/10}/200+\epsilon$ and assume $d\le1/10$.
Number the components from zero. The [pivot](ChargeLimit/TransportPivot.lean)
satisfies $|v_4|\ge9/10$. Define
\[
 q=u_4/v_4,\quad r=u-qv,\quad
 k=(1+|q|^2)^{-1/2},\quad m=-kq,\qquad \widehat r=k u + m v.
\]
[`Close.unique_unit`](ChargeLimit/TransportFit.lean) proves
uniqueness under $k>0$, $k^2+|m|^2=1$ and $\widehat r_4=0$.
The combination is selected **before** testing against any external
word. For $U(r)=(r_2-r_0,r_3-r_1)$ one obtains
$k\ge1/2$, $|U_1(\widehat r)|\ge1/4$ and
\[
 |q-1|+|U_1(r)-1|+|U_2(r)|\le13d\le L_N^{-9/10}+13\epsilon .
\]
The subscripts 1 and 2 on $U$ name the two currents. The
[finite identities](ChargeLimit/TransportRun.lean) include the
periodic summation formula and
\[
 k\,b^{\rm ren}=kx+my-R_N\widehat r,\qquad
 b^{\rm ren}=x-qy-R_N r.
\]

Along [any filter](ChargeLimit/TransportSchedule.lean) with
$L_N\to\infty$ and $\epsilon\to0$, one has
[$q\to1$, $k\to1/\sqrt2$, $U(r)\to(1,0)$](ChargeLimit/TransportLimit.lean).
In ordered-product coordinates the **divided bare pair** tends to
[$(1/2,0)$](ChargeLimit/TransportOrdered.lean). This conclusion
places no bound on the ratio of the two current renormalizations.

## Normalization and the one-label bound

Let $J_N=U(\widehat r)$, with scaled current readings $J_s$ satisfying
$\|J_{s+1}\|\le4\sqrt{L_{s+1}}\|J_s\|$. The needed reference size is
$\|J_0\|$, denoted $a_N\Lambda_N$ in the source. The two-component
hypothesis distinguishes it from the five-dimensional reading
transport. [`Current.size`](ChargeLimit/TransportNorm.lean) gives
$1\le4(\prod_{j<N}4\sqrt{L_{j+1}})\|J_0\|$.
[`Run.Valid.equation`](ChargeLimit/TransportBreaking.lean)
bounds the initial high projection of $x-qy$ by $5C_{N-1}/2$.

Both endpoint prices and the tail can be paid by three copies of
$\prod_{j<N} C_j$. Consequently the
[explicit result](ChargeLimit/TransportNormal.lean) for
$0\le s\le N$ is
\[
 \frac{\|T_s\cdots T_{N-1} b^{\rm ren}\|}{\|J_0\|}
 \le 50\, m_{0,s}^{503/1000}\,m_{s,N}^{-997/1000}.
\]
For arbitrary $\delta>0$, [`Budget.uniform`](ChargeLimit/TransportUniform.lean)
gives a single $K_\delta$ with
\[
 \frac{\|T_s\cdots T_{N-1} b^{\rm ren}\|}{\|J_0\|}
 \le K_\delta\,m_{0,s}^{1/2+\delta}\,m_{s,N}^{-1+\delta}.
\]
[`Budget.Covers`](ChargeLimit/TransportBudget.lean) requires a
common majorant for the pre-ratio costs by edge and positive
exponents $m(j)\to\infty$ with
$(4C_j)^{m(j)}\le L_{j+1}$ on visited edges. One may take
$m(j)=1000J_{j+1}$. Only a finite initial segment needs the
[reserve](ChargeLimit/TransportReserve.lean). This quantifier order
allows cutoff- and period-dependent arrays. The weaker tail exponent
$-1+2\delta$ in the source is recorded as `Budget.paper`.

These results concern a single insertion in the specified channel.
No estimate on a multi-label return, measure denominator, contact
product or separated physical word follows without further control.
The [opposite-charge argument](REFLECTED.md) has its own inputs.
