# Restricting the physical current tests to a hyperplane

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the selected four-space functional
of [Zero selection §3](zero-selection.md) and the physical
local maps of [Local flux](flux-collapse.md).

We will use **all derivatives on a plane** to detect an
operator identity. One difficulty is that weak convergence
of the scaled kernels gives no information about their
restrictions, even when those restrictions exist at every
fixed scale. We give the estimates for that step. No
continuous spatial rotation or spectral cone for the
physical theory is used.

## 1. Point tests

Let $I_j$ be the maps of [Thin frame §5](thin-frame.md)
at the interior levels $j$ close in $x_j$ to the square
of the initial $x$ of each plateau. Write $a_j$ for the mesh,
$\lambda_j=1+\log\log x_j$, $P_j=\exp(\lambda_j^3)$,
$X_j=\exp(\lambda_j^7)$. The chosen levels have at least
$\lambda_j^{10}$ further interior steps on the same plateau
by [Same vacuum §4](same-vacuum.md) and the step sizes in
[Short §1](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).

The assertions are as follows, for arbitrary fixed field weights
and list length.

1. All separated physical kernels on four-space are smooth.
   For every derivative their bounds are $C\eta^{-K}$ with
   $\eta$ the lesser of one and the minimum pair distance.
   The constants are independent of the positions. The exponent
   need not be sharp.
2. For unit bounded vectors $v_i$ in free coordinates the
   separated kernels
   \[
     a_j^{4n}\omega\left(\prod_{i=1}^n
               (I_jv_i)(a_j y_i)\right)
         -\left\langle\prod_{i=1}^n v_i(y_i)\right\rangle_0         \tag{1}
   \]
   tend to zero in every $C^m$ norm on compact subsets of
   the separated configurations. This includes all derivatives
   normal to a common coordinate plane. The factor $a_j^4$
   per field is for the volume of its test in Thin frame (2).

The second conclusion will allow us to test an **exactly**
vanishing Ward sum for jets on a plane, divide by the norm
of its unknown generator in these coordinates, and pass to
a free rational identity. No lower bound on that norm will
be required.

## 2. Two scales of separated tests

In coordinates $y=x/a_j$ use the full $B_j$ of Local
flux §2 before taking the quotient. Work with centered
positive-weight fields. A unit simply deletes an argument.
The first profile is in a fixed small ball, and the others
in balls of the same fixed bounded radius with mutual gaps
at least $c>0$ in $y$ units. Allow arbitrary distances.
All ordinary profiles have norm bounded by one in $C^h$,
where $h$ depends only on their list and weights. We increase
it finitely in the preliminary bounds below. The test on
each field is in the scaled coordinates, including in the
following notation for expectations.

**One scale.** For every such product the modulus of its value
is at most $P_j^C$. Indeed, the estimates at and above $j$ of
Thin frame §2 require only the lower separation. For a subset
use any one participating label to count roots of cover $n$.
The count is at most $C(M_{j,l}+(1+n)b_l)^4$ at $l\ge j$,
independent of the diameter of the subset. Below $j$ work
in summed root norms. If the physical positions are far apart,
choose a common grid with fixed large cells and fixed positive
physical margins as in [Volume currents §3](volume-currents.md).
Group into cells before filling by reflections. Apply Thin
frame §2 in each occupied cell, restoring joint scalar numbers
by partitions. The cell estimate is independent of where the
labels were in that cell. Apply the product bound of Volume
currents (6). Work at fixed positions before taking the volume
limit. The constants obtained are uniform. These arguments
use the finite-order seminorms on single labels from
[Fixed period §§1–3](fixed-period.md) with the finite
additional derivatives of the profile slots on the full list.
There is no joint contact on these supports.

**One finer test.** For an interior $s>j$ put $D=M_{j,s}$ and
$z$ in the first ball. Take the first insertion now in $B_s$
coordinates with shape $\phi(D(y-z))$ in place of its profile.
Let $u$ be any fixed cut of the same parity at least its
weight $b$. Use the subtraction of Local flux §3 with output
shape $\psi(D(y-z))$, $\int\psi=1$. For unit shape and
vector data and bounded smooth output families, the
coefficient through $u$ has size at most $P_s^C$. For the
centered difference $Z$ with this output, we claim
\[
                   |\omega(ZW)|\le C P_s^C D^{-u-1+1/100} .          \tag{2}
\]
Here $W$ denotes the remaining ordinary labels. Their
seminorm order $h$ in this bound may be fixed **before**
$u$ is chosen.

First note the improvement from $X_s$ to $P_s$ for a single
input. This is [Generation Lemma 3](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md)
on one label. Indeed, at the earlier comparison level of ratio
$R$ in that proof use the moment formula on each of the two
singleton arrays, input $v$ on $\phi$ and proposed correction
$d$ on $\psi$. The proof used on the output in Local flux §3
applies to the input as well, with the same reading matrix.
For the difference with vanishing corrected coordinate this
gives
\[
   |\mu_\phi(v)-\mu_\psi(d)|
       \le P_s^C(1+|d|)R^{-1+1/100}.
\]
Here the moment maps are truncated through $u$. The
right side includes the $R^{-3}$ and $R^{-u}$ errors
of the separate readings. The input moments are bounded,
and $\mu_\psi$ has bounded inverse. Absorb the last term.
Thus (4) of Local flux holds for this difference with
$P_s$ in place of $X_s$. The assertion also holds with a
factor $A$ on the coefficient and right side of (2) if
the finitely many required input shape seminorms cost $A$.
For example, if a shape is compressed by a factor $B\ge1$,
one may use $A=C_u B^{C_u}$. The finite field lists, reading
orders, Taylor tests and norms used for a single insertion
in the window are fixed at $u$. Equivalently take a bound
on the finitely many shape derivatives in the one-label
comparison, including the moment quadrature.
To prove (2) at fixed regulators give $Z$ the extra
factor $D^\theta$, $\theta=u+1-1/100$, already at the
start. Use the linear difference of the singleton
insertions with their full singleton subtractions. One
never tests two labels for this difference. At levels
$j\le l\le s$ its total nonscalar cost is bounded by
$P_s^C M_{j,l}^{\theta}$ by the cancellation just proved.
For $l>s$ the separate estimates, including the factor
$D^\theta$, also give $P_s^C M_{j,l}^{C_u}$. For ordinary
labels use the one-scale estimates at $j$. Thus at
$l\ge j$ all singleton costs are bounded by
$P_s^C M_{j,l}^{C'}$.

For a subset of at least two labels, the gain at the first
join is from the separation on the **coarser** scale $j$.
It costs at most $\exp(-c' M_{j,l}^{19/20}/b_j)$ after
retaining the usual cover. This absorbs every fixed power
of $M_{j,l}$ at cost $P_j^C$. As in Thin frame §2 use it
on the forcing at a join, leaving $M_{j,l}^{-8}$ after
the singleton growth, the step polynomial and the bounds
on proper subsets. Linear propagation with the child sum
costs $L^{101/100}$ per step. Hence the joint array and
joint number increment per root cost at most
$P_s^C M_{j,l}^{-7}$, including the returns above $s$ where
the two alternatives for $Z$ can join separately. Additional
powers of $b_l$ and any one-step ratio at the joining scale
are absorbed using the stage bounds of Volume currents (8).
Sum over roots as in the one-scale argument. For $l<j$ the
singleton $D^\theta Z$ obeys the stronger bound
$P_s^C M_{l,j}^{-\theta}$ and all subsets obey
$P_s^C M_{l,j}^{-29/10}$ in total norms by the same
geometric induction. Only the nonnumeric part enters forced
joins. The entire singleton number cancels by subtraction.
Joint numbers sum to at most $P_s^C$.

The filled estimate now has exactly the proof of Thin
frame §2 at $j$, using radius $c_1 P_s^{-C''}$ and
a sufficiently large fixed growth exponent per label
above $j$. To check the scale polynomials in the one-cell
sum use $P_l^{\rm step} M_{j,l}^{-1/10}\le P_j^C\le P_s^C$
for $l\ge j$. There is no change of radius at $s$.
Multi-cell costs use the same fixed physical margin and
the radius ratios of Volume currents (3), also for
scalar outputs. The bound after reflection is $P_s^C$
with $D^\theta$ included. Apply the bound also to the
one-point value of the difference and all required sublists
to center the labels. This proves (2). In this estimate the
ordinary labels are evaluated before the positive marked
sums. Their single arrays involve only their own columns
and their own profile slots. Every higher product in the
estimate is a join with no new profile reading, since no
two supports meet. Thus taking $u$ large can increase the
step constants and the starting index for that reading,
but never differentiates an ordinary test again.

Take $z$ at one fine site first, choosing the convergent
coefficient subsequence for the single profile in question.
As in Local flux §3 translate the centered formula for
$Z,W$ in the limiting state. The same coefficient works
for all $z$ in the first ball. For fixed $j$ the bounds
hold for all sufficiently large $s$. For the uniform
argument they hold whenever $j$ and $s$ are sufficiently
large and the two shape supports stay in the allowed
separated boxes.

## 3. Uniform tails and point convergence

Localize each variable by a translated smooth cutoff of fixed
size in $y$ with the gaps of §2. Let $w$ be the largest of
the $n$ Euclidean frequency lengths and suppose it is attained
on the first argument at $p$. Given $B>0$, the localized
Fourier transform is bounded by $C_B w^{-B}$ for
\[
                         \log w\ge\lambda_j^{7/2}.                 \tag{3}
\]
This holds uniformly at the indicated $j$ for large $j$.
For fixed $j$ it holds beyond a possibly higher threshold.

Take the last interior $s$ such that $D=M_{j,s}\le w$.
For all fixed constants $C$,
\[
                      P_s^C(w/D)^C=w^{o(1)} .                      \tag{4}
\]
In fact $\lambda_s\le 1+\log\log(x_j+C'\log w)$.
When $\log w\le\lambda_j^8$ all intervening steps and
the next one are interior in the same plateau. There
$\log(w/D)\le C\lambda_s^{1/10}$. Otherwise use the gap
bound of [Expansion (7)](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
giving $\log(w/D)\le C\lambda_s^{13/2}$. In the latter range
$\lambda_j^{13/2}=o(\log w)$ and the additional iterated
logarithm of $\log w$ costs less as well. This proves (4)
in both ranges, also for fixed $j$ as $w$ grows.

Write $f$ for the first localization. Integrate (2) against
$e^{ipz} f(z)\,dz$, using as input **in the original**
$B_j$ coordinates the profile
\[
             w^4 e^{ip(y-z)}\rho(w(y-z))
\]
with $\rho$ compact smooth of integral one and all higher
moments below $m$ zero. Such shapes follow by a finite
Vandermonde system on dilates. The integrated input differs
from $e^{ipy}f(y)$ by $O(w^{h-m})$ in $C^h$ by Taylor's
formula. With the ordinary spectator cost this contributes
at most $P_j^C w^{nh-m}$, so choose $m>B+nh+3$.

For the change of list use the ordered products of Local
flux (6) on the interval $[j,s]$. In particular
\[
  |B_s^{-1} B_j|_{\le b}\le C P_s^C D^{b-4+1/100},\qquad
  |B_j^{-1} B_s|_{\le u}\le C_u P_s^C D^{1+1/100}.
\]
Here profile derivatives are in the units of the indicated
endpoint, with their factors included in the matrices.
The second inequality uses $v\ge3$. It follows also directly
from the drop estimate there divided by the starting units
at $j$. In the input the shape in $D$ units has seminorms
bounded by powers of $w/D$. Thus after integration the
error in (2) costs at most
\[
           C_u w^{4+(n-1)h} P_s^C (w/D)^C
                             D^{b-4+1/100-u-1+1/100}.
\]
Take $u>B+nh+b+4$. This term is within (3).
For the output take
$\psi=(1+(D/w)^2\Delta)^k\psi_0$ with $\int\psi_0=1$,
where $\Delta$ acts in the shape variable. This is a
bounded family for fixed $k$, with unchanged integral.
After integrating, its profile is the convolution of
$\psi_0(D\,\cdot)$ with
\[
       e^{ip\,\cdot}\left(\frac{2i p\cdot\nabla+\Delta}{w^2}
                                             \right)^k f .
\]
Use the one-scale estimate at $j$ through $u$, with
order $h_u$. The profile costs $C_{u,k}D^{-4}w^{h_u-k}$.
The coefficient costs at most
$C_{u,k} P_s^C(w/D)^C w^4 D^{b-4+1/100+1+1/100}$
after changing back. Choose $k>B+nh_u+b+6$.
This proves (3). The order of choices is $h$, then
$u$, then $h_u,k$, and only then the frequency
threshold. Terms with a unit in the largest frequency
slot instead use integration by parts directly on its
localization with the one-scale bound on the other
slots.

For frequencies below (3), the difference in (1) on
these cutoffs in bounded rescaled regions has Fourier
transform bounded by
$C e^{-\lambda_j^4}(1+w)^C$ by Thin frame (2).
Its integral times $(1+w)^m$ tends to zero, for any
fixed $m$, by the strict inequality $7/2<4$. Above
the threshold take $B>4n+m+1$ in (3), using rapid
decay on the localized free kernel too. Fourier inversion
proves the second assertion of §1.

For the first assertion use the one-scale bound $P_j^C$
even for the low frequencies, now with no diameter condition.
This gives $C\exp(C_m\lambda_j^{7/2})$ for each required
rescaled derivative. For a given physical separation $\eta$
choose the first sufficiently late interior level with
$a_j\le\eta$. This level need not be near the middle
of a plateau.

* The scaled gaps are bounded below. The inverse spacing
  is at most $C\eta^{-2}$ by the interior gap estimate.
* For any such interior level start the high frequency
  estimate at $\log w\ge\lambda_j^8$. Now the second
  case of (4) suffices throughout. The low range costs
  $\exp(C_m\lambda_j^8)$, still subpower in $1/a_j$.
  Change the input list by Local flux (6), and include
  the factors $a_j^{-4n-m}$ for undoing the test volumes
  and taking physical derivatives. All these costs are
  polynomial in $1/\eta$. If $\eta$ is bounded below
  use a single sufficiently fine fixed interior level
  and the same Fourier argument.

This proves §1, including uniform bounds on differentiated
words translated arbitrarily far from the other words.

## 4. Vanishing of the Ward sum on a plane

For any one of the four local odd maps $q$ of Local flux,
and any ordered word $W$ of point fields at distinct sites
in a common coordinate hyperplane, we have
\[
                             \omega(qW)=0.                          \tag{5}
\]
Every order of normal and tangential differentiation of
each entry is allowed. The action on the product is the
graded sum. This uses the selected zero of the single
current flux. No algebra of the local odd maps is needed
for (5).

Take the plane $t=0$. Use the reflected forms of Volume
currents §3 on positive-side point words. These are limits
of the forms on separated smooth approximations by §1.
On their quotient the inward shifts form a strongly
continuous self-adjoint contraction semigroup. Indeed
shifting either side by $s\ge0$ gives the same pairing.
Cauchy–Schwarz gives log convexity of the squared norm as
a function of inward displacement. It is bounded at large
displacement by §1 and hence nonincreasing, also for null
vectors by the same product inequality. Continuity follows
from smoothness. The operators are positive by splitting
the shift in half. This constructs the semigroup first on
the completion of the separated word space, in each
coordinate direction.

Use the following device from [Cone §2](../overlap_adjoint_20261205/overlap_forward_cone_dec26.md)
on **both** sides of the current-word pairing. For an
integer $k\ge1$ put
\[
        p_k(x)=x\sum_{l=0}^{k-1}((1-x^2)/2)^l
                        =\sum_{i=1}^{2k-1} c_i x^i .
\]
Then $p_k(x)\ge x$ for $0\le x\le1$, $\sum c_i=1$ and
$\sum c_i i^m=0$ for every odd $m<k$, since
$p_k(e^{-v})=1/\cosh v+O(v^k)$ at zero. Thus for any
positive combination $B(t)$ of squared norms of words on
the plane moved in by $t/2$,
\[
               B(t)\le\sum_i c_i B(it).                            \tag{6}
\]
Indeed on the vector already moved by $t/2$ use spectral
calculus on the shift by $t$ with the polynomial $p_k(x)/x$.
In $B(it)$ the argument is the positive integer $i$ times
$t$. There is no vector assumed at zero.

Take a real spatial cutoff $\phi$ equal to one on radius
three and zero beyond radius four, $\phi_R(z)=\phi(z/R)$,
$\chi=\phi*\phi(-\,\cdot)$. Let $A_R(t)$ be the sum
of the squared norms of the time components of the two
spin components of $J$ on $\phi_R$ at time $t/2$, divided
by $R^3$. By [Energy sign §4](energy-sign.md) this is the
cap integral of $\chi(z/R) g_4(t,z)$ for the conserved
current pairing $g$. The opposite current gives the same
norm: reflection reverses the order, exchanging the odd
currents cancels the time-index sign, and $C\gamma_4$
is symmetric. The overall factor $\int\phi^2$ is kept
in $\chi(0)$. Full inversion makes $g$ odd. The unweighted
flux around zero vanishes by [Zero selection (2)](zero-selection.md).
For $0<t\le1$ this gives
\[
       A_R(t)=o_R(t)+O(R^{-2}t^{-K_A}),\quad
       o_R(t)=\int_0^t\!\!ds\int (1-\zeta(z))
              g_l(s,z)\partial_l(\chi(z/R))\,dz,                   \tag{7}
\]
summing spatial $l$. Here $\zeta$ is even, identically
one on radius one, zero beyond radius two. To verify (7)
remove $|s|\le t/2,\ |z|\le1/2$ from the slab
$|s|\le t$. The two outer caps contribute $2A_R(t)$.
On the removed surface replace $\chi(z/R)$ by $\chi(0)$,
at cost $C R^{-2}t^{-K_A}$ by §1 and evenness. Its
remaining flux is zero. On the rest of the near part
the same bound holds for the integrated divergence since
$\partial_l(\chi(z/R))=O(R^{-2})$ there and all points
have distance at least $t/2$. This proves (7) with fixed
$K_A$ independent of $k$. The far part $o_R$ is smooth
odd on $[-1,1]$ with $C^k$ norm at most $C_k R^2$ by
§1. Consequently (6) gives
\[
       A_R(t)\le C_k(R^{-2}t^{-K_A}+R^2 t^k)
                     \qquad ((2k-1)t\le1).                         \tag{8}
\]
Only odd $W$ contribute to (5). Translate $W$ spatially
and average against $R^{-3}\psi(z/R)$ with real even
$\psi$ of integral one supported on radius one. Write
$W_R$ for the average, $\Theta$ for time reflection,
$\Psi=\psi*\psi$ and $T$ for translations. Let $B_R(t)$
be $R^3$ times the sum of the squared norms with displacement
$t/2$ of $W_R$ and of $(\Theta W)_R$. In terms of
$G(s,z)=\omega((\Theta W)T_{(s,z)}W)$ this is
\[
        B_R(t)=\int\Psi(z/R)(G(t,z)-G(-t,z))\,dz .
\]
The minus is the exchange of two odd words after translation.
On a fixed ball containing all spatial differences with
margin the modulus of the integral is at most $C_W t^{-K_W}$
by §1. Outside, it is smooth odd with $C^k$ norm at most
$C_{W,k} R^3$. Apply (6) to obtain
\[
                 B_R(t)\le C_{W,k}(t^{-K_W}+R^3t^k).               \tag{9}
\]

Translation invariance gives $\omega(q W_R)=\omega(qW)$.
Use the flux with spatial cutoff $\phi_R$ between times
$-t,t$, taking smooth approximants to the caps. This is
allowed by §1, (2) of Local flux on a product and positive
separation for each $t>0$. The two cap integrals cost at
most $2\sqrt{A_R(t)B_R(t)}$ by reflection at $\pm t/2$.
The spatial-gradient part is a smooth odd function of
$t$ with $C^k$ norm at most $C_{W,k}R^2$. Indeed it is
integrated from $-t$ to $t$ and has distance at least
$R$ from the translated supports for large $R$. Take
the signed sum with $c_i$ at times $it$. It preserves the
left side and leaves at most $C_{W,k}R^2t^k$ from the
spatial-gradient term. Take $K\ge\max(1,K_A,K_W)$,
$t=R^{-1/(4K)}$, $k=20K$ with $K$ integral. For large
$R$ one can apply (8)–(9) at every required time. The
product is $O(R^{-3/2})$ and the gradient error is
$O(R^{-3})$. This proves (5) for both chiralities.
Conjugate by proper signed permutations for any coordinate
plane. In particular, on taking a single field of either
parity, **all** the unit coefficients retained in Local
flux §1 vanish.

## 5. A hyperplane suffices for the residual vector test

In [Rotation detectors §4](rotation-detectors.md), replace
the global Ward assumption (4) by the Ward identity at
distinct points in a common coordinate hyperplane, including
all separate normal derivatives there. Require the operator
$A$ to commute with field derivatives and use the coordinates
of §1. The conclusion $A=0$ still holds.

To prove this, take any of the two arbitrary data and
the exactly killed spectators in that proof. Apply the
physical Ward sum to the transformed fields at the rescaled
points, with the factor $a_j^{4n}$. For each multi-order
of normal derivatives multiply also by $a_j$ per derivative.
Since $A$ commutes with derivatives, the derivatives act on
the original correlation or on the correlation with **the
same undifferentiated matrix** inserted. Divide by the
norm of $I_j^{-1} A I_j$ on the fixed cut, using the target
cut for the output. Only the two data terms survive. After
taking one convergent matrix subsequence, §1 gives zero
for every normal derivative of the left side of Rotation
detectors (5) **on the plane**, including order zero.
The limit on the undifferentiated fields is rational in
all the point coordinates. Near every distinct configuration
on the plane its normal Taylor series converges. Varying the
tangential coordinates too gives zero on an open set, hence
identically, for example by clearing the free propagator
denominators. Now the bilocal count and the single alternating
probe in that proof apply unchanged. This inference uses
analyticity only after taking the normalized limit.

For $A$ a component of a mixed anticommutator less a
translation, the required Ward assumption follows directly
from (5). Indeed $q$ and $\bar q$ act pointwise with all
derivatives by Local flux and §1. Apply (5) again after
acting with the inner map on the word, and add the two
orders. The cross actions on distinct positions cancel.
A translation gives zero by simultaneous translation
invariance even for the normal direction. This leaves
only the action on the specified low generators to check.
A global supersymmetry Ward identity, or a proof of the
spectral cone for any restricted family, is unnecessary
as an input to this test.
