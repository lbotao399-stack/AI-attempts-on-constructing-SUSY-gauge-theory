# A second test from grouped source coefficients

This section is independent of the four-slot concentration proof.
It localizes **which coefficient** must survive for high-degree
sources. It also gives a direct finite-cutoff probability bound
when a mean and an $L^1$ comparison error are available, without a
variance estimate. Its one-band asymptotic probability bound by
itself is weaker than [ObserverRank](../overlap_adjoint_20261205/ObserverRank/README.md).

## 1. A finite law

Work on any finite measure $\pi$ and fix a family of lists $l$
of $2k$ slots with weights $\sum_l|c_l|\le C$ on each draw.
Assume the indicated integrability and measurability. Write
$Y$ for a reference reading, $W=\sum_l c_l w_l$ for a comparison
and
$$
 g\le\left|\int Y\,d\pi\right|-\int|Y-W|\,d\pi,\qquad g>0 .
$$
Suppose $w_l^2=\det(L_l E R_l)$ and all entries of these square
matrices have modulus at most $D>0$. Write
$D_k(D)=\sqrt{(2k)!}\,D^k$. The determinant expansion gives
$|w_l|\le D_k(D)$. A nonzero $w_l$ needs $\operatorname{rank}E\ge2k$.
Consequently
$$
           \pi\{\operatorname{rank}E\ge2k\}\ge g/(C D_k(D)).        \tag{1}
$$
Indeed the entire comparison vanishes outside this event and is
bounded on it. There every observer of rank $r$ misses at least
$2k-r$ directions in the image of $E$ if $r<2k$. No prescribed
ordering between the observer and the draw is needed.
See [Capacity](Capacity.lean), [Envelope](Envelope.lean),
[Vacuum](Vacuum.lean) and [Packet](Packet.lean). The hypothesis
on the square holds in particular for the physical Pfaffian.
If $D=D_*/\rho$ on the positive trajectory with bounded $D_*$,
then (1) costs a constant times $\rho^k$.
[Scale](Scale.lean) gives an explicit onset beyond which that
beats any $K e^{-cu}$ at fixed $c,K,L>0$, $L>1$, with the
integer delay $\rho=L^{-\lceil\sqrt u\rceil}$.

## 2. A two-band alternative

Let the skew matrix on each list split as
$R A_l + T B_l$, $R,T>0$, where each entry of $A_l,B_l$ has
modulus at most one. Assume $\operatorname{rank}A_l\le r_1$,
$\operatorname{rank}B_l\le r_2$ on each draw, allowing random
caps. Keep the joint signs and write
$$
   \operatorname{Pf}(z A_l+w B_l)=\sum_{i=0}^k p_{li} z^i w^{k-i}.
$$
Let $W_i=R^i T^{k-i}\sum_l c_l p_{li}$, so $W=\sum_i W_i$.
Then
$$
 W_i=0\text{ off }D_i=\{r_1\ge 2i,\ r_2\ge 2(k-i)\}.
$$
Indeed the degree in $z$ of $\det(z A_l+B_l)$ is at most the
rank of $A_l$. Expand in rows. Any nonzero determinant with
$i$ rows taken from $A_l$ needs that many independent such rows.
The degree of the squared Pfaffian is twice the degree of a
nonzero Pfaffian. Interchange the two channels for the second
bound. This proves the statement **after grouping all assignments
of the same count**, and is false in general for a single pairing.

There is a constant $c_{ki}$ depending only on $k,i$ such that
$|p_{li}|\le c_{ki}$. For an explicit choice evaluate at $w=1$,
$z=1,1/2,\ldots,1/(k+1)$, bound the modulus by $D_k(2)$, and
multiply by the sum of the absolute degree-$i$ coefficients of
the corresponding Lagrange basis. Hence at least one $0\le i\le k$
obeys
$$
 \boxed{\displaystyle
 \frac{g}{k+1}\le\left|\int W_i\,d\pi\right|
       \le C c_{ki} R^i T^{k-i}\pi(D_i) .}                        \tag{2}
$$
The index may depend on the cutoff. This proof uses no independence
of the channel ranks or the weights, nor integrability of
individual height terms beyond the finite cap.
[Mixing](Mixing.lean), [Sampling](Sampling.lean),
[Channels](Channels.lean), [Sectors](Sectors.lean) and
[Separation](Separation.lean) prove these implications. In
particular the formal input in Channels is the homogeneous
square identity for the marked coefficient polynomial.

## 3. Application with the massive comparison

For example take a fixed pure retained list combination with
positive lower limit of the absolute uncut signed mean as in
[the fixed-height argument §3](../mass_gap_u1_u07_fixed_height_20261229/README.md),
conditional on that input. Use the same sea and its grouped
uncut reading $Y$, without adding a new scalar. Use ordinary
centered lines of the comparison below $a x^{-1+\epsilon}$.
For each fixed degree the difference from $Y$ tends to zero in
$L^1(\pi_m)$. To see this, use the subtraction expansion of
[Sharp §2](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md)
with the marked high pairs paid by
[Values (5)](../overlap_adjoint_20261205/CriticalHeights/values.md)
at this upper edge. At least one marked high pair costs
$C x^{\eta-\epsilon}$ with $\eta=1/(4J)$, the remaining
uncut coefficient has bounded integrated absolute value, and
the comparison of all ends in the retained part has rapid
error by Sharp (2). Increase the common onsets for the finite
groups of fixed tests as in Transfer. This argument does not
require an absolute bound on all individual low matchings.

Split the remaining portion at $a x^{-1-\epsilon}$. The two caps
$r_1,r_2$ are the actual ranks of the regular band and the deeper
region, including the kernel in the latter. The row norm and
massive inverse estimates allow
$$
 R=C_J x^{\eta+\epsilon},\qquad
 T=C_J x^{-1+\eta}/\rho .
$$
Thus (2) pays the inverse mass only on the $k-i$ truly deep
lines. On an event with $r_1<r+j$, every grouped term with
$2i\ge r+j$ vanishes there. If $2(k+1-h)\ge r+j$ then all
terms with fewer than $h$ deep pairs vanish there. The number
of deep pairs here counts lines in the exterior coefficient,
not distinct eigenvalues. No conclusion about an absolute
variation on individual, possibly repeated, sharp heights is
needed or inferred.

The [main result](transfer.md) addresses a different integral.
It controls the mass of the **uncut** true word on a small-rank
event even if a majorant obtained by summing the separate
channels in (2) diverges.
