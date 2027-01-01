# From the actual separated fields to the soft stress estimate, with finite energy cutoffs

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 1 January 2027.
Input main **c0acad9ce14bbab6b79b84128e6fcccfd19fa138**.

Use the original selected four-AP massless adjoint Majorana overlap on
periodic SU(2) links, zero angle, trivial imposed center, signed
normalization with all saturations and the cutoff-first limits of
[the common source proof](corrected_ward_sources_jan01.md).
Fix a good sector with $e=0$. We prove [Rapid (1)](overlap_ward_rapid_jan01.md)
for this sector. The only low-energy spectral assumptions here are the
positive cone and the simple invariant vacuum. The field, local
supersymmetry and short-distance assumptions are essential.

[Locality](../mass_gap_20261227/gap_curl_locality_dec27.md) below means
the original odd-curl argument at the input commit. We rederive the
bounds through (11) there for the corrected fields, then replace
§§4–6 there by an estimate directly on the original sector.
In particular the local operations below involve only bounded
energy truncations. Their lack of exact locality is estimated.

## 1. Translation bands before using the two-site identity

Write $P_L=1_{[0,L]}(H)$, $k$ for output minus input four-momentum,
and a subscript $t$ for a smooth transfer shell $t/2\le |k|\le2t$.
Such multipliers act by integrating translates. The inverse-transform
$L^1$ cost is unchanged by any invertible linear change of variables.
All smooth cutoffs below have fixed bounds after the indicated dilations.
We use this calculus only on energy-compressed fields. There is no
momentum expansion of a short-distance product.

Use [Operators (5)–(9), (24)](overlap_schedule_operators_dec26.md)
and [Sectors, Theorem 3](overlap_schedule_sectors_dec26.md) on the
common smooth domain. For a field with a polynomial point bound on
bands, a compact smooth time convolution has, between the unit
energy intervals $I_j=[j,j+1)$ and $I_k$, bound
$$
       c_N(1+j+k)^m(1+|j-k|)^{-N}.                                \tag{1}
$$
Indeed insert a smooth translate of a cutoff equal to one on the
time transfers $[j-k-1,j-k+1]$. The transform of the test and its
first two derivatives on the enlarged interval give the indicated
inverse-kernel bound. The same holds for a spacetime Schwartz smear
by integrating in space. A spatial mollifier of unit $L^1$ cost can
be removed by bounded-band convergence followed by (1) with higher
input powers. The estimate holds with fixed variations and adjoints.
This gives the smooth-domain locality by the separated-site
approximation in [Descent §3](../mass_gap_20261227/gap_separated_descent_dec27.md).
All bounds in this section apply also to families with common support
radius after smearing and common graph estimates on the needed
variations.

For an odd local smear $A$ let $A_{\mathbf x}$ be its spatial translate.
For a spectral subprojection $F\le P_L$ and a spatial Schwartz test $h$,
discarding one positive square gives
$$
 \left\|\int h(\mathbf x) A_{\mathbf x}\,d^3\mathbf x\, F\right\|^2
 \le\iint |h(\mathbf x)h(\mathbf y)|
 \|F\{A_{\mathbf x}^*,A_{\mathbf y}\}F\|\,d^3\mathbf x\,d^3\mathbf y
 \le c_{L,A}\|h\|_2^2 .                                            \tag{2}
$$
The difference variable lies in a fixed ball by locality. Inside,
use Cauchy–Schwarz at fixed difference and the two one-sided band
bounds. Thus a spatial transfer box costs the square root of its
volume. Point forms can be treated on a bounded **transfer** interval
by a fixed compact time convolution whose transform is nonvanishing
there and a smooth inverse on that interval.

Restrict also two transverse momenta in $F$ to intervals of length
$\delta\le1$. For an even smear $B$, use real charges $Q_0$ whose
squares give four spanning null translations with the fixed
[Forward cone (30)](overlap_forward_cone_dec26.md) normalization.
On each patch use a component of modulus at least $ct$ and
$\{Q_0,[Q_0,B]\}=[Q_0^2,B]$. The inner variation is odd local.
The two narrow widths of its transfer box are at most
$c\min(\delta,t)$, the third at most $ct$. The outer charge costs
$c\sqrt L$ and the derivative inverse costs $c/t$. Hence
$$
 \|F B_t F\|\le c_{L,B}\min(\delta,t)t^{-1/2},\qquad
 \|F(B-\omega_\lambda(B)1)F\|\le c'_{L,B}\sqrt\delta.              \tag{3}
$$
The two sums are over $t\le\delta$ and $t>\delta$. To identify
the zero-transfer part, subtract the norm-convergent shell sum.
A bounded distribution in the translation variable supported at
frequency zero is constant. Average the translates over dilates
of a smooth probability supported in an open spacelike cone away
from zero. On local preparations commute through by locality.
On the vacuum the spectral theorem gives convergence to the invariant
projection in every fixed graph norm. The graph core and the uniform
bounds for translates extend the result to band vectors, after which
one may compress by $F$. Each nonzero shell averages to zero.
This argument is in the original sector at each fixed scale.
It needs no convergence rate. For odd fields the same computation
uses the graded commutation and the vanishing odd vacuum value.

Apply (3) to the even anticommutator in (2) translated back to one
endpoint. On the fixed ball of differences compositions have common
graph bounds. Its vacuum value is bounded by the sum of the two
vacuum norm squares. The improved coefficient of $\|h\|_2^2$ is
$$
       |B_R|(\|A\Omega\|^2+\|A^*\Omega\|^2+c_{L,A}\sqrt\delta),
 \tag{4}
$$
where $B_R$ is the ball of allowed differences. Crucially the
first two terms do not grow with $L$.

Use the extremal boost of Locality §2 fixing the offsets. For
$U_\eta^{-1} A U_\eta=e^{j\eta}A$ undoing the boost on the transformed
vectors costs $e^{-j\eta}$. Put $t=Es$, $s,L>0$ fixed with $s\le cL$.
Boost first by $\log(1/(EL))$ when $EL\le1$. The transformed band is
bounded, with spatial transfer widths $cEs,cEs,cs/L$. For the sharper
bound instead boost by $\log(1/(Es))$. The transformed transfer
is bounded, widths $cEs,cEs,c$, transformed band at most $cL/s$ and
transverse band widths $2EL$. Use (4) at that **fixed** $L/s$.
The time smear needed for the latter estimate is independent of $L/s$
because it inverts only on the transfer interval. This proves for odd
$A$ and even $B$ of weight $j$
$$
\begin{aligned}
 \|P_{EL}A_{Es}P_{EL}\|&\le c(EL)^{j+1}(s/L)^{3/2},\\
 \|P_{EL}B_{Es}P_{EL}\|&\le c(EL)^{j+1}(s/L)^{1/2},\\
 \limsup_{E\downarrow0}E^{-j-1}\|P_{EL}A_{Es}P_{EL}\|
   &\le c\,s^{j+1},\\
 \limsup_{E\downarrow0}E^{-j-1}\|P_{EL}B_{Es}P_{EL}\|
   &\le c\,L^{1/2}s^{j+1/2}.                                      \tag{5}
\end{aligned}
$$
The even estimates use a patch where the weight-one null component
is bounded below by $cEs$. Apply the odd bound to the two inner
variations of weight $j+1/2$, multiply by $\sqrt{EL}$ and divide by
$Es$ **in the unboosted frame**. This gives the last power
$\sqrt{EL}(Es)^{j+3/2}/(Es)$. For a point field the allowed open
set of axes spans its extreme components as in Locality §2.
For a separated product we use only the axes actually fixing the
offsets and the nonvanishing samples of the descent.

In particular the centered axial vector has band norm at most $cE^2$
by summing the even vector bound. Its $q'$ variation $a$ costs at most
$cE^{5/2}$. On a transfer shell, division of
$q a_n=\partial_n\varphi$ for $\sigma=\varphi-v$ costs
$c\sqrt E\, E^{5/2}(t/E)^{3/2}/t=cE^2(t/E)^{1/2}$.
Sum and use (3)'s centering argument. The mixed primitive of the
two-form $b$ costs $c(E^{1/2} E^{5/2}+E E^2)$, and its pure
plus primitive has pure dotted spin two and zero mean, so it costs
$cE^3$ by (5). This supplies the small-band bounds in
[corrected descent §4](corrected_ward_descent_jan01.md), without
using that section's conclusion.

## 2. Shell and vacuum bounds for the corrected curl

Now use [corrected descent (5)–(6)](corrected_ward_descent_jan01.md).
The nonzero $v$ in the division comes from the corrected separated
pair. There are finitely many chosen circles, samples and smooth
patches. With $R=1/(EL)$ and $1\le r\le R$, (5) in the units $rH$
and the weights there give
$$
\begin{aligned}
 \|P_{EL}(M_r)_{Es}P_{EL}\|
   &\le c r^{-4}(rEL)^3(s/L)^{1/2}
     =c r^{-1} E^3 L^{5/2}s^{1/2},\\
 \|P_{EL}(W_R)_{Es}P_{EL}\|
   &\le c(EL)^{9/2}(s/L)^{3/2},\\
 \limsup_{E\downarrow0} E^{-3}\|P_{EL}(M_r)_{Es}P_{EL}\|
   &\le c r^{-1}L^{1/2}s^{5/2}\quad(r\text{ fixed}).
\end{aligned}
$$
The first and third estimates apply to $Z_{w,n}$ at unit scale.
The last limsup passes under $dr/r$ by the first bound extended by
zero past $R$ and $\int_1^\infty r^{-2}dr=1$. For the higher dotted
spins use the odd bounds in (5) with $j\ge3/2$. The gradient terms
linear in the same spinor on each circle drop out before estimation.
The charge costs $\sqrt{EL}$, the curl costs $Es$, and the
higher-spin term carries **two** derivatives. Explicitly the even
terms cost at most $c(Es)\sqrt{EL}\,E^3 L^{5/2}s^{1/2}$
and the higher-spin terms cost $c(Es)^2(EL)^{5/2}(s/L)^{3/2}$.
The endpoint $W_R$ has an additional factor $Es$ after recovery.
Thus for the odd curl $C$ of [Curl (2)](overlap_curl_identity_dec27.md)
and its adjoint,
$$
\begin{aligned}
 \|P_{EL}C_{Es}P_{EL}\|&\le c E^{9/2}L^3s^{3/2},\\
 \limsup_{E\downarrow0}E^{-9/2}\|P_{EL}C_{Es}P_{EL}\|
    &\le c(Ls^{7/2}+s^{9/2}).                                     \tag{6}
\end{aligned}
$$
The second line is for fixed $L,s$ with constant independent of them.
There is no residual zero transfer since the curl itself is a derivative.

For vacuum input and strictly timelike output the limsups of the odd
and even estimates in (5) vanish. Here are the details of that step.
In the second boost the remaining timelike region has bounded energy,
transverse radius $cEs$ and $0<p^0-|\mathbf p|\le c(Es)^2$, by
contraction of the opposite light component. The fixed time smear
of the odd field applied to $\Omega$ has spectral measure $\mu$
with bounded spatial density, by (2) tested on arbitrary spatial
Schwartz functions. For its average by a smooth spatial rotation
kernel $f$ of integral one, Cauchy–Schwarz and the solid angle of
this region bound the projected square divided by $(Es)^2$ by
$$
 c\|f\|_2^2
 \int_{p^0\le c,\ 0<p^0-|\mathbf p|\le c(Es)^2}
                        |\mathbf p|^{-2}\,d\mu(p) .
$$
It tends to zero since $|\mathbf p|^{-2}$ is locally integrable
against this spatial density. For the difference from the rotational
average apply (2) on $\Omega$ with the same fixed locality radius.
After division by $(Es)^2$ the bound is a constant times the squared
vacuum norms of the difference and its adjoint. These go to zero
as the rotation kernels approach identity, **after** the energy limit.
The even estimate follows by the inner odd variations and charge
commutation with the spectral projections. This yields the strict
timelike version of (6) by the same integral majorant.

For the punctured null surface use the positive matrix measure
of $R_\mu\Omega$ as in Locality §3. Covariance averaged against
a smooth compact Lorentz-group test makes its density on this orbit
smooth relative to the invariant measure, by local product coordinates
of the orbit map. The range of the positive density has a unitary
little-group action in the inverse metric on the range. Both null
rotations act unipotently and hence trivially there. Their common
fixed vectors in the vector representation form just the momentum
line. The skew derivative $p_1 R_{2+}-p_2 R_{1+}$ therefore has zero
null part. The $q'$ variation commutes with the joint spectral measure
and kills the vacuum. The same reasoning applies to the adjoint.
After eliminating the origin by the derivative, sum the strict shell
bounds using the first line of (6) as majorant. This gives
$$
 E^{-9/2}(\|P_E C\Omega\|+\|P_E C^*\Omega\|)\longrightarrow0 .
 \tag{7}
$$

## 3. A bounded calculation in the original sector

Keep the Hilbert space and use units $H/E$, charges $Q/\sqrt E$,
translations $U(x/E)$ and the scaled field
$X_E(x)=E^{-9/2}C(x/E)$. Through (16) all band and graph symbols refer
to these units. Write $N=1+H/E$. The first line of (6) summed over
shells gives a uniform polynomial point bound on $P_L$. For $EL$
above the fixed small-energy range use the original high-energy
bound and $E^{-9/2}\le c L^{9/2}$. Thus (1) holds uniformly for
$X_E(f)$ for every fixed Schwartz test and for all fixed derivatives,
adjoints and charge variations with increased powers. In particular
(7) on bounded bands followed by the tails in (1) gives
$\|X_E(f)^*\Omega\|\to0$.

There is an important distinction between the following two estimates.
The polynomial estimate just obtained is uniform in all bands. A
**linear** estimate is available in the limit on each *fixed*
truncation $K\ge1$. For a compact smooth $f$, form the symmetric
two-copy matrix $T$ with off-diagonal entries $X_E(f),X_E(f)^*$
in that order, and put $T_K=P_K T P_K$ with the cutoff on both copies.
For every fixed nonnegative integer $l$,
$$
 \limsup_{E\downarrow0}\|{\rm ad}_{H/E}^l(T_K)N^{-1}\|
                  \le c_{l,f}\qquad\text{for every fixed }K.        \tag{8}
$$
In fact on unit intervals $j,k$ the second line of (6) has
$L=1+\max(j,k)$. The transfer shell $s$ costs
$c((1+j+k)s^{7/2}+s^{9/2})$ times $c_{l,M,f}(1+s)^{-M}$
from the test multiplier with $l$ time derivatives. It contributes
only if $2s\ge |j-k|-1$. Below any small radius use the first line
of (6), giving a tail bounded by $cL^3s^{3/2}$ for the sum up to $s$.
The high end of the band has bounded transfer for fixed $K$.
Consequently at each fixed $j,k$ the limiting upper bound is
$c_{l,M,f}(1+j+k)(1+|j-k|)^{-M}$ for arbitrary $M$.
Dividing by $1+k$ costs at most a further $2+|j-k|$ after removing
$1+j+k$. Take the limsup first on the finite set of blocks and
use the resulting summable row and column bounds. No estimate on
a jointly increasing $K(E)$ is used.

For every fixed integer $m\ge0$ this proves, for sufficiently small
$E$ depending on $K,m,f$,
$$
 \|[N^m,T_K]\psi\|\le c_{m,f}\|N^m\psi\|,\qquad
 \|N^m e^{itT_K}\psi\|\le e^{c_{m,f}|t|}\|N^m\psi\|.
 \tag{9}
$$
Indeed $[N^m,T_K]$ is the sum over $1\le l\le m$ of
$\binom ml{\rm ad}_N^l(T_K)N^{m-l}$, to which (8) applies.
Differentiate the graph norm squared and cancel the symmetric term.
Unlike (9), the tail bound
$$
 \|N^m(T-T_K)\psi\|\le c_{m,f} K^{-1}\|N^{m+p}\psi\|                \tag{10}
$$
holds for all small $E$ and $K$ by (1) with a fixed sufficient
loss $p$. Use $(1-P_K)T+P_K T(1-P_K)$ and one spare energy power on
each tail. All three estimates are uniform under translations.

Fix $\lambda>0$ here as a **smoothing parameter** in the notation of
Locality (17), distinct from the previously fixed sector index. Let
$A_K$ be the upper diagonal entry of $1-\exp(-T_K^2/\lambda)$ and
$X_K=P_K X_E(f)P_K$. These are bounded operators and
$$
 0\le A_K\le1,\quad A_K\le\lambda^{-1} X_K X_K^*,\qquad
 \|(1-A_K)X_K\|\le\sqrt{\lambda/(2\exp(1))}.                       \tag{11}
$$
The last inequality maximizes $|x|e^{-x^2/\lambda}$. In particular
no self-adjoint extension of $T$ is required.

### The error of localizing with a nonlocal cutoff

Suppose $f$ is supported in a double cone of radius $\eta\le1$.
Let $F$ be a remote translate of either entry of $T$ or its first
charge variation, with spacelike separated supports, acting on both
copies. On smooth vectors $TF=(-1)^{|F|}FT$. Replacing $T$ by $T_K$
therefore has error at most $c_{m,f}K^{-1}$ as an operator from
a sufficiently high graph norm to graph norm $m$, by (10) and (1).
Differentiate
$e^{itT_K} F e^{-i(-1)^{|F|}tT_K}$, integrate and use (9).
The bound becomes $c_{m,f}|t|e^{c'_{m,f}|t|}/K$ with a fixed loss
of input powers. Integrate against
$\sqrt{\lambda/(4\pi)}e^{-\lambda t^2/4}dt$ to get
$[A_K,F]$ with error $c_{m,f,\lambda}/K$ in these norms.
The same computation gives boundedness of $A_K$ in each graph
norm, uniformly in $K$ for sufficiently small $E$ at that $K$.

Here is the second exchange explicitly. Let $Q_0$ denote one of
the real scaled charges. Graded Jacobi gives
$$
 [[Q_0,A_{K,x}],F_y\}
 =[Q_0,[A_{K,x},F_y]\}-[A_{K,x},[Q_0,F_y\}].
$$
For $F_y$ an entry of $T_y$ each term on the right is bounded by
$c_{m,f,\lambda}/K$ with additional input powers. Replace $F_y$ by
its compression using (10) and the graph bounds just proved.
Apply the same differentiated exponential with the two copies now
on the $y$ factor, first to $A_{K,x}$ and then to $[Q_0,A_{K,x}]$.
This bounds both $[A_{K,x},A_{K,y}]$ and
$[[Q_0,A_{K,x}],A_{K,y}]$ by $c_{m,f,\lambda}/K$ with finite graph
loss. Only finitely many orders in (9) are used for each requested
output order. Positions cost no additional constants.

Smooth the contractions by translating with a compact real kernel
at scale $\eta$ and denote the smoothed translates by $\widetilde A_x$.
Use a fixed shape, integral one and sufficiently small support so
its transform is invertible on the needed bounded transfers in
the next units. At spatial distances larger than a fixed multiple
of $\eta$, the preceding estimates still hold, also after differentiating
one kernel with a constant depending on $\eta$. Since $Q_0^2$ generates
a translation, we have
$$
 \{[Q_0,\widetilde A_x],[Q_0,\widetilde A_y]\}
 =[[Q_0^2,\widetilde A_x],\widetilde A_y]
   -[Q_0,[[Q_0,\widetilde A_x],\widetilde A_y]\}.
 \tag{12}
$$
Both terms have band norm at most $c_{\eta,f,\lambda}/K$ on $P_1$.
This is the required substitute for exact locality. The constants
here need no control as $\lambda$ or $\eta$ decreases.

## 4. The small local contraction estimate, with the order of limits explicit

We claim, still writing $P_1$ for the unit band of $H/E$,
$$
 \limsup_{K\to\infty}\limsup_{E\downarrow0}
         \|P_1 A_K P_1\|\le c\eta ,                                 \tag{13}
$$
where $c$ is independent of $f,\eta,\lambda$. There are two distinct
steps in this bound. An approximate spacelike commutator cannot just
be divided by the transfer radius down to zero.

First bound the entire low ball, **uniformly in $K$**. Put
$B_E=X_E(f)X_E(f)^*$. Its local graph bounds and those of its first
variations are uniform by (1). Take a nonnegative Schwartz density $h$
of integral one with compactly supported transform, for instance the
normalized square modulus of a Schwartz function with compactly supported
transform. Write $h_\delta(x)=\delta^4 h(\delta x)$ for $0<\delta<1$.
By the full-width case of (3), summing the shells of radii at most
$c\delta$ with the fixed rescaled multiplier gives
$$
 \left\|P_1\int h_\delta(x)(B_E)_x\,d^4x\,P_1\right\|
 \le \|X_E(f)^*\Omega\|^2+c_f\sqrt{\delta}.
$$
On $P_1$, $X_K X_K^*\le B_E$ in forms, also after any translation.
Use (11) and positivity of $h_\delta$. Take a smooth cutoff equal to
one near zero supported where $\widehat h$ is nonzero, and dilate it
in transfer by $\delta$. This exact low cutoff is obtained from the
average by the smooth multiplier given by the quotient of the cutoff
by $\widehat h$ in the divided variable. Its cost is independent of
$\delta$. Thus the low part of $P_1 A_K P_1$ costs at most
$$
          c\,\lambda^{-1}
                 \big(\|X_E(f)^*\Omega\|^2+c_f\sqrt\delta\big).       \tag{14}
$$
This avoids assuming a positive averaging kernel with a flat transform
around the origin.

For the complementary transfers change units to energy $\eta H/E$,
charge $\sqrt\eta\, Q_0$ and spacetime coordinate $x/\eta$.
The same vectors now have energy at most $\eta$. In these units
$\widetilde A$ has a fixed smooth profile. Its norm and the norm of
its time derivative are bounded by the $L^1$ norms of that profile
and its derivative, since $A_K$ is a contraction. Consequently
the odd commutator with the charge and its adjoint are uniformly
bounded on the unit band as maps to the Hilbert space. Indeed
the commutator of the energy with $\widetilde A$ bounds the energy
of its output on that band, and the square-root charge bound applies.
For the physical band under study use (12) off a fixed spatial ball.
In (2) this gives, for the odd commutator and spatial kernel $g$,
$$
        c\|g\|_2^2 + c_{\eta,f,\lambda} K^{-1}\|g\|_1^2
$$
as a bound for the **square** for sufficiently small $E$ at each $K$.
The first constant is absolute for the fixed charge and profile.
On a shell of radius $t$ use a spatial cutoff of widths $ct,ct,ct$.
Then $\|g\|_2\le c t^{3/2}$ and $\|g\|_1\le c$. The smooth shell
and angular multipliers act on the compressed result at bounded cost.
Use the outer charge and inverse derivative as in (3). Undo the
smoothing on the fixed transfer range of the unit band, obtaining
$$
       c\sqrt{\eta t}
       +c_{\eta,f,\lambda}\frac{\sqrt\eta}{t\sqrt K} .                \tag{15}
$$
Only $c_1\eta\delta\le t\le c_2\eta$ occurs for the complementary
piece. The lower transition of the cutoff in (14) has uniformly
bounded multiplier cost on these shells. At **fixed** $\delta,\eta,f,\lambda$
the second term sums to at most $c'_{\eta,f,\lambda}/(\delta\sqrt K)$.
The first sums to at most $c\eta$. Take $E\downarrow0$, then
$K\to\infty$, then $\delta\downarrow0$ using (7) and (14).
This proves (13). The order prevents the leakage of the compressed
operators from being treated as a summable infrared error at fixed $K$.

## 5. Removing the tests and returning to the stress tensor

Choose a Schwartz $g$ with transform one on the transfers of the
unit band of $H/E$. For any $\epsilon>0$ and fixed $\eta$ choose a
smooth $f$ in the double cone of radius $\eta$ such that
$$
       \sup_{0<E\le E_*}\|(X_E(g)-X_E(f))P_1\|<\epsilon .             \tag{16}
$$
This follows from the **uniform polynomial** estimate (1), without
a growing-band version of (8). In detail, transfers from this band lie
in the closed forward cone translated by $-2e_0$, since an input
with energy at most one has spatial norm at most one. Tests with
transform compactly supported off this closed set annihilate the
right band. Their sum with tests supported in the double cone is dense
in Schwartz space by the one-sided density proof of Locality (20).
An annihilating distribution vanishes on an open spacetime box and
has Fourier support in the indicated translated cone up to sign.
Pairing with any spatial test in the box leaves a time distribution
with one-sided frequency support that vanishes on an interval. Its
Fourier–Laplace extension continues through that interval by zero,
so the distribution vanishes at all times there. A compact time-frequency
cutoff now bounds the spatial frequencies as well, so spatial analyticity
extends vanishing from the spatial box to all space. Removing the
cutoff gives zero. By (1) a fixed finite Schwartz seminorm controls
the one-sided operator error uniformly in $E$. This proves (16) by
one approximation at that seminorm.

Since $P_1 X_K P_1=P_1 X_E(f)P_1$ and
$\|P_1 A_K\|^2\le\|P_1 A_K P_1\|$, (11) yields
$$
 \|P_1 X_E(0)P_1\|
 \le \epsilon+\sqrt{\|P_1 A_K P_1\|}
       \left(\sup_{E\le E_*}\|X_E(g)P_1\|+\epsilon\right)
           +\sqrt{\lambda/(2\exp(1))}.
$$
The left side is independent of $K$. Take the ordered limits of (13)
and then decrease $\lambda$, $\eta$ and $\epsilon$ to zero. The
constant multiplying $\sqrt{c\eta}$ is independent of the chosen
small-cone approximant $f$. In the original units this proves
$$
            \lim_{E\downarrow0}E^{-9/2}\|P_E C P_E\|=0 .
$$
The adjoint obeys the same estimate. With the original nonzero
charge coefficient, [Sector (3)–(4)](../mass_gap_20261227/gap_sector_dec27.md)
identifies the polarized variation with the two irreducible pieces of
the continued traceless hook
$D_{\alpha\beta\gamma}=\Pi(\partial_\alpha\Theta_{\beta\gamma}
 -(3\varsigma/8)\partial_\gamma\mathcal C^3_{\alpha\beta})$.
Use both chiralities before any real projection. One charge costs
$c\sqrt E$ and commutes with the transfer multipliers. The first
line of (6) at $L=1$, $s=t/E$, summed below $t$, gives
$$
 \max_I\|P_E D_I P_E\|=o(E^5),\qquad
 \max_I\|P_E(D_I)_{\le t}P_E\|
       \le c E^{1/2+9/2}(t/E)^{3/2}=c E^{7/2}t^{3/2}
       \quad (0<t\le E).
$$
These are the two required inputs to [Rapid §2](overlap_ward_rapid_jan01.md).
No step excluded states of arbitrarily small positive energy or used
a decay rate on the full vacuum complement.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
