# One gap for a family of sectors by averaging and bounded energy cutoffs

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Li Botao, operator. OpenAI Codex GPT-6 /root.
Research after D08, D09 and F05. Main input
**8050f2740bc2237c508c00f275188c3d2c42de19**. The first estimate
needed here is control of a varying sector's boosted vacuum columns
at enough scales to start the iteration with one common tolerance.

## Result and inputs

Fix one of the theories selected in
[Application §§1–2](../overlap_adjoint_20261205/overlap_gap_application_dec27.md)
**73c0755ff6ccb44c5aed0196ce2dcff814558b8f**. Keep the construction
and November hypotheses there. The gauge links are periodic SU(2).
Take one massless adjoint Majorana half-overlap with the prescribed
collar, positive exponent, original orientation, all saturations,
four antiperiodic spin axes, zero angle, trivial imposed center and
one physical vacuum denominator. Remove the cutoff at fixed physical
period before taking the selected period limit. The coupling is one
of the almost-everywhere choices with zero vacuum energy density and
positive separated chiral constant. Its value and the selection stay
fixed throughout the proof.

Use the following analytic results with their stated hypotheses.

* [Nonvanishing](gap_nonvanishing_dec27.md)
  **db9b5c803b8e8a260c570a14ef044d43b34a7564** and
  [Descent](gap_separated_descent_dec27.md)
  **a046b43518cbd0b8e5e67475ab84aad0e2a076db** give the simple-root
  input $v_\lambda^2=\xi>0$, the separated identities and the
  finite-patch recovery. In particular $|v_\lambda|^{-1}=\xi^{-1/2}$.
* Use the common full-measure family and the graph, approximation
  and coarse bounds of
  [Uniform §1](../overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md)
  **a2a80e3ffc7dbffc004a23dcb4d8cdf2b03a9052**. Include the cited
  November energy estimates, the joint translation spectrum, vacuum
  uniqueness and cyclicity in each sector, and smooth-domain graded
  locality for the fields, adjoints, variations and their products.
* Use [Curl §§1–3](gap_curl_locality_dec27.md)
  **245ece04edc5cc37323482d22c8e54d2e7b28239** for the box and
  transfer estimates, including (7)–(9), and
  [Sector §§1–3](gap_sector_dec27.md)
  **83446d92ef8b538238f644477c7d1870041ae275** for the real hook,
  normalized local charge, interpolation and high-transfer bounds.
  We give the vacuum improvement, lift and start of the iteration
  below. The proof uses neither a gap in a limiting theory nor a
  common rate of continuity of the sectors' spectral measures at
  the light cone.

Write $P_b=1_{[0,b]}(H_\lambda)$ and $\Omega_\lambda$ for the unit
vacuum in a sector of this family. The conclusion is
$$
 \exists d>0\quad\forall\lambda\qquad
 P_d\mathcal H_\lambda=\mathbb C\Omega_\lambda,\qquad
 p\in\operatorname{supp}(H_\lambda,\mathbf P_\lambda)
 \quad\Longrightarrow\quad p=0\ \text{or}\ p^2\ge d^2 .             \tag{1}
$$
Here $p^2=(p^0)^2-|\mathbf p|^2$. In the original space the low
projection equals the whole invariant projection. The same mass
bound holds there. We obtain the order of quantifiers in
Application (7) by an alternative argument. There is no claim of a
lower bound common to different couplings, or a numerical value of
the first mass. In particular, the deductions here do not settle
the remaining renormalization questions of the construction ledger.

The two main points are a count of disjoint invariant mass windows
and a bounded cutoff that tends to infinity sufficiently slowly.
The second keeps the locality error under control for each fixed
spatial box. It would be incorrect to sum that error through
infinitely many shrinking boxes at a fixed cutoff.

## 1. Suppression of a neighborhood of the cone

Take a covariant array $F_i$ of $m$ point fields. For a Borel set
$S$ of bounded energy in the forward cone write
$\mu_i(S)=\|P(S)F_i\Omega_\lambda\|^2$. These are the consistent
vacuum columns on bounded bands. One can define them using a
Schwartz smear whose transform is one on the band. No global
finite norm of a point field on the vacuum is required. The
spectrum condition is understood in every spectral set below.
Suppose uniformly in the sectors that, for $0<b\le r_0$,
$$
 \mu_i(p^0\le b)\le C b^p,
 \qquad |D_{ik}(\Lambda^{-1})|^2\le c N^q                         \tag{2}
$$
for the boost of rapidity $\log N$ along any unit axis and its
field matrix, $N\ge1$ integral. In the second inequality use the
matrix that expresses the boosted vacuum column in terms of the
original fields. It suffices to have the bound for both signs of
the rapidity. Constants are independent of $N$.

Set $R_N(b)=\{p^0\le b,\ 0\le p^2\le (b/N^2)^2\}$. For every
$b>0$ and $N$ with $3b/N\le r_0$,
$$
 \mu_i(R_N(b))\le 27m^2 c C\,3^p\,b^p N^{3+q-p}.                  \tag{3}
$$
Indeed code a unit direction $x$ by the three integers
$\lfloor N(x_a+1)\rfloor$ and take one unit axis $u$ in each
occupied cell. Then $|x-u|^2\le3/N^2$. For a null vector $(t,tx)$
the new energy under the downward boost along $u$ is
$$
 \tfrac t2\{N(1-x\cdot u)+(1+x\cdot u)/N\}\le 2t/N .
$$
For any momentum in the rim add
$(p^0-|\mathbf p|,0)$ to the corresponding null vector. Its time
component is at most $b/N^2$ since
$(p^0-|\mathbf p|)^2\le p^2$. It adds at most $b/N$ to the
boosted energy. At zero spatial momentum use any occupied cell.
There are at most $(2N+1)^3\le27N^3$ such cells. For each, bound
the column on the whole inverse image of the energy band $3b/N$
by covariance, the triangle inequality and (2). Sum the squared
bounds over the cover by subadditivity of the scalar measure.
This proves (3), including the vertex.

For the odd curl $C(z)$ of Curl §3 and its adjoint the bound is
$p=9$ by Curl (9) and the geometric sum there. In the skew
undotted contraction the determinant is one. The three free
dotted slots act by the tensor cube of a two-spinor matrix.
A boost on one slot is $a\,1\pm b'\,\mathbf u\cdot\sigma$,
where $a=(\sqrt N+1/\sqrt N)/2$ and
$b'=(\sqrt N-1/\sqrt N)/2$. Every entry has modulus at most
$\sqrt N$ since $\mathbf u\cdot\sigma$ is Hermitian with square one.
Use all eight slots before symmetrizing, with repeated components
identified by symmetry. Equivalently polarize the cubic at a fixed
finite set of directions. Thus $q=3$ also for the conjugate, giving
$O(N^{-3})$ after division by $b^9$.

For the rank-three real hook the corresponding values are
$p=10,q=6$. Each vector boost entry is bounded by $N$, including
the spatial block $1+(\cosh(\log N)-1)uu^\top$. The bound on the
ordinary compressed tensor follows by the last charge variation
of the coarse curl bound. Thus (3) is $O(b^{10}/N)$. In particular
the entire null cone has zero mass for either array by increasing
$N$ at each fixed $b$ and then taking a countable union. The same
proof applies to the real tensor in Xu Appendix D.1 upon summing
its coarse shell estimate first, with the zero-transfer term
removed by centering. The timelike strict shell estimate then
sums by dominated convergence and gives the full strict vacuum
estimate. This conclusion uses covariance of bounded spectral
columns, with no little-group disintegration.

## 2. Averaging at fixed sector in each block

Let $e_j=1/(j+1)!$, starting at $j=0$. Say that a nonnegative
quantity $a(\lambda,j)$ is small in mean when for every choice
of sectors $\lambda_n$
$$
 \frac1{n+1}\sum_{j=n}^{2n}a(\lambda_n,j)\longrightarrow0 .         \tag{4}
$$
The sector is allowed to change at the next block. This is
equivalent to convergence of the supremum of the block averages
to zero by choosing a witness in each bad block. It does not
control the average of the pointwise suprema. Finite sums with
fixed nonnegative coefficients and square roots preserve (4).
For integrals use the dominated convergence theorem on the
finite averages for the chosen sequence of sectors. A common
integrable majorant is sufficient. This argument never integrates
a supremum over the sector space.

Fix $K>0$ and a positive integer $N$. The complementary windows
$$
 I_j=\{(Ke_j/N^2)^2<p^2\le (Ke_j)^2\}                              \tag{5}
$$
are Lorentz invariant. They are pairwise disjoint for
$j\ge N^2$ because $e_{j+1}/e_j=1/(j+2)$. For any one fixed
family of finite vector measures $\nu_\lambda$ with bounded
total masses, $\nu_\lambda(I_j)$ satisfies (4). Fixed scalar
multiples of the energy and both endpoints give the same
assertion. The windows belong to the **output** before the
boost, independently of the transfer patch.

Here is the version of the vacuum argument in Curl §2 needed for
these windows. Fix $s,L>0$ and use $E=e_j$, $\epsilon=sE$.
For an odd form of weight $h$ in Curl (5), keep the projection
to $I_j$ on the vacuum output. Use the compact time smear on
the bounded transformed transfer interval. Call its vacuum
vector $\psi_\lambda$ and its measure $\nu_\lambda$. A fixed
change to the units $rH$ just multiplies the endpoints in (5)
by the required powers of $r$. With constants depending on the
fixed parameters, the output after the boost is contained in
$$
 I_j\cap\{p^0\le c,\ |\mathbf p_\perp|\le c\epsilon\}.
$$
For this assertion the input is the vacuum. On such a column
a smooth transfer multiplier acts by its symbol on output
momentum, so the projection can be imposed before undoing the
time smear. The latter inverse has bounded cost on the specified
interval. The vector $\psi_\lambda$ is independent of $j$.
Its norm and the norm for the adjoint are bounded uniformly
in $\lambda$ by Uniform §1.

Denote the displayed projection by $P(W_j)$. We claim
$$
 \epsilon^{-2}\|P(W_j)\psi_\lambda\|^2
 \quad\text{is small in mean.}                                    \tag{6}
$$
The spatial marginal is bounded by $C$ times Lebesgue measure
by Curl (2) on the vacuum. For $|\mathbf p|\le b$ its part in
the cylinder costs at most $C'\epsilon^2 b$. For the other
part fix an approximate identity of nonnegative mass one on
the rotation group, supported in an angle $\delta$. Average
the rotated vectors with this density. Jensen's inequality,
rotation covariance and invariance of (5) bound the projected
square of the average by
$$
 C_\delta\,\epsilon^2 b^{-2}\nu_\lambda(I_j).
$$
Indeed at radius at least $b$ the allowed fraction of rotated
directions is at most $C\min(1,\epsilon^2/b^2)$, and the
density has finite supremum for fixed $\delta$. The same
estimate follows using two opposite caps. For the residual
vector use Curl (2) with spatial widths
$C\epsilon,C\epsilon,C$, dropping all the other restrictions.
After division by $\epsilon^2$ the cost is bounded by a fixed
constant times the sum of the squared vacuum norms of the
residual smear and its adjoint. Here the anticommutator used
for this estimate is that of the **local residual field**.
No locality of a mass projection of that field is required.

These two residual norms go uniformly to zero as
$\delta\downarrow0$. For compact polynomial smears use
continuity of the rotated tests and the common graph bounds.
For compactly time-smeared products and segment terms first
use the uniform approximants of Uniform §1 and unitarity,
then rotate the approximants. Supports stay inside a fixed
slightly enlarged ball. Thus the limsup of (4) applied to
(6) is bounded by $C'b$ plus the residual cost, by (5).
Send $\delta$ and $b$ to zero **after** taking the block
limit. This proves (6).

Undo the boost. The weight contributes $\epsilon^h$, and
(6) gives smallness in mean of the vacuum norm divided by
$\epsilon^{h+1}$ for the projected odd form. For an even form
on a nonvanishing transfer patch, apply this estimate to each
odd inner variation of weight $h+1/2$. The outer charge kills
the vacuum, commutes with the spectral restriction and costs
at most $C\sqrt{EL}$. Division by the transfer costs $C/(Es)$.
Thus the strict improvement in Curl (6) holds in mean on (5)
for each fixed $s,L$. The argument works for either chirality
using the corresponding field, with transfer reversed for
the adjoint.

## 3. The entire vacuum column

Apply §2 to Curl (8) on the shell of radius $Es$, with
$L=K$ fixed. The projection (5) commutes with the translations,
the transfer multipliers on the output column and the charge
actions there. The finite linear elimination of
[Descent §5](gap_separated_descent_dec27.md) can therefore be
performed on the restricted column. Its gradient terms cancel
before estimation. The curl costs $C Es$. The inverse of the
cosine on these small shells is bounded in the multiplier
norm, and the inverse of the sector value has common modulus.

More explicitly, on dividing the $M_r$ term by $E^3$, its
coarse norm is at most $C r^{-1}K^{5/2}s^{1/2}$ by Curl (7)–(9).
At each fixed $r$ its projected vacuum norm after division is
small in mean by §2, applied in units $rH$. Set it to zero
past $1/(EK)$, and also at any finitely many initial indices
where the estimates have not begun. The majorant is integrable
against $dr/r$ from 1 to infinity. Take the block limit under
this integral. The extra charge and the curl supply
$O(\sqrt{EK}\,Es)$. The $Z$ term obeys the same calculation
at fixed unit scale. For $Y_>$ both derivatives cost $O(Es)$,
so that the weight $3/2$ case uses the odd estimate just proved,
and the higher weights have a spare positive power of $E$.
The endpoint $W_{1/(EK)}$ has a spare factor $Es$ from the
curl. These arguments give (4) for the shell's restricted
vacuum norm divided by $E^{9/2}$.

The ordinary bound after this division is $C K^3 s^{3/2}$.
It sums geometrically over dyadic shells below a fixed
multiple of $K$. The constant-transfer term vanishes in
each original sector by the derivative and centering in Curl
§§1,3. Consequently the same smallness in mean holds on
$P_{Ke_j}P(I_j)$. The remaining squared norm after division
by $e_j^9$ is bounded by $C K^9/N^3$ by (3), uniformly once
$j$ is large. We may now send $N\to\infty$. For each positive
integer $K$ this proves (4) for
$$
 f_K(\lambda,j)=e_j^{-9/2}\sum_a
 \big(\|P_{Ke_j} C_a\Omega_\lambda\|
       +\|P_{Ke_j} C_a^*\Omega_\lambda\|\big) .                    \tag{7}
$$
Use a fixed finite spanning list of cubic polarizations for
the two projections in Sector §1. This step proves a statement
about moving-block averages. No claim about a uniform limit
at every energy has been used.

The operator bound needed next does not require the strict
version of the boosted estimate. For **any** sequence of
sectors and energies $E_i\to0$,
$$
 \limsup_i E_i^{-9/2}
 \|P_{E_i L} (C_a)_{E_i s} P_{E_i L}\|
 \le C(Ls^{7/2}+s^{9/2}).                                        \tag{8}
$$
Here $L,s$ are fixed before the limit, and $C$ is independent
of them. For clarity, in Curl (4) the error in the squared
estimate after dividing out spatial volume costs
$C_{L/s,A}\sqrt{2EL}$ on the boosted bands. It tends to zero
at fixed $L,s$ by Uniform §1, leaving the bounded vacuum
norms with no dependence on $L/s$. Thus the non-strict
estimates (5) and (6) of Curl apply on this sequence. For
$M_r$ the resulting upper limit after division by $E^3$ is
at most $C r^{-1} L^{1/2}s^{5/2}$. Use the integrable coarse
majorant above to pass the upper limit through the integral.
The remaining charge and derivative give $Ls^{7/2}$. The
two derivatives and (5) of Curl give $s^{9/2}$ for $Y_>$.
The endpoint drops out. This proves (8), also for the adjoints.

## 4. A sequence of bounded operators in the original sectors

Suppose $j_i\to\infty$, $E_i=e_{j_i}$ and the sectors
$\lambda_i$ satisfy $f_K(\lambda_i,j_i)\to0$ for every
positive integer $K$. In this and the next section write
$H_i=H_{\lambda_i}/E_i$, $N_i=1+H_i$, use translations
$U_{\lambda_i}(x/E_i)$ and rescale the real charges by
$E_i^{-1/2}$. Write $P_{i,L}=1_{[0,L]}(H_i)$.
For one of the odd components put
$X_i(x)=E_i^{-9/2}C_a(x/E_i)$. We will prove
$$
             \|P_{i,1} X_i(0) P_{i,1}\|\longrightarrow0 .           \tag{9}
$$
There is no identification of vectors in different Hilbert
spaces in this proof.

Here are two different graph estimates. Let $P_{i,[j]}$ denote
the spectral projection on $[j,j+1)$ in the scaled units.
For every Schwartz test $f$ and each $M$,
$$
 \begin{aligned}
 \|P_{i,[j]}X_i(f)P_{i,[k]}\|
 &\le p_M(f)(1+j+k)^m(1+|j-k|)^{-M},\\
 \limsup_i\|P_{i,[j]}X_i(f)P_{i,[k]}\|
 &\le c_{M,f}(1+j+k)(1+|j-k|)^{-M}.                              \tag{10}
 \end{aligned}
$$
The first has a continuous seminorm independent of $i$.
It follows as in Curl (12)–(13) from the common coarse
$L^{9/2}$ bound at small physical energy and the common
higher polynomial above the fixed threshold. Restrict the
time transfer smoothly to the interval around $j-k$ and use
the inverse-transform $L^1$ cost. The second line holds at
each fixed pair $j,k$. To see it take $L=1+\max(j,k)$ in
(8), multiply on the rescaled annulus by $\widehat f$, and
sum. The multiplier costs at most $c_{M',f}(1+s)^{-M'}$
for arbitrary $M'$, by rescaling the annulus and bounding
finitely many derivatives. Only $2s\ge |j-k|-1$ contributes.
Below radius $s$ the coarse bound $CL^3s^{3/2}$ controls the
tail uniformly as $i\to\infty$. There is no constant term,
and the transfer is bounded by a fixed multiple of $L$.
This justifies taking the upper limit and gives the second
line by taking $M'$ large. Both lines hold for the formal
adjoint and all fixed time derivatives of $f$. In particular
the first gives bounds from sufficiently high graph powers
to any given graph power by weighted row and column sums.
These apply also to fixed products, commutators with charges
and translation derivatives. All are uniform under translation
of the individual smears.

Fix a compact smooth $f$. Double the Hilbert space with the
same grading on both copies and set
$$
 T_i=\begin{pmatrix}0&X_i(f)\\ X_i(f)^*&0\end{pmatrix},
 \quad L_i\in\mathbb N,\quad
 Y_i=P_{i,[0,L_i)}T_iP_{i,[0,L_i)} .
$$
Cutoffs and charges act diagonally. Choose $L_i\to\infty$
slowly enough that for each $a\ge0$,
$$
 \|(\operatorname{ad}H_i)^a Y_i\,N_i^{-1}\|\le C_{a,f} .            \tag{11}
$$
Indeed for $j,k<n$ and $a\le n$ impose the second line of
(10) with $M=5$ on the differentiated smears, enlarging
each positive constant by a factor two. This is eventually
possible for the finite list. Choose increasing starting
indices for $n=1,2,\ldots$ and take $L_i=n$ between successive
indices. Commuting through the spectral cutoffs differentiates
the smear. Division by $1+k$ loses at most $2+|j-k|$.
The summable row and column bounds give (11). The choice
works for every translate at once, by unitarity. Only the
compressed $Y_i$ has been given the linear bound.

For clarity about domain errors call a family $B_i$ controlled
if for each integral $m\ge0$ some integral $s\ge0$ gives
$\|N_i^m B_i N_i^{-s}\|\le C_m$ on the smooth domain in
the sense of the bounded extension. Write $B_i\simeq0$ when
the bound can be taken to tend to zero, with one fixed $s$
for each $m$. When parameters such as a pair of spacelike
translates occur, these estimates are uniform over the
parameters specified. The relation is stable under finite
sums and multiplication on either side by controlled families.
For a composition take the input exponent for the left
factor as the required output exponent for the right one.
By (10), $Y_i-T_i\simeq0$. Indeed on the left or the right
of $T_i$ the discarded projection gains a factor at most
$(1+L_i)^{-1}$ at the cost of one further graph power.
The same holds for translated copies and commutators with
the scaled charges or their squares. Each $Y_i$ is a bounded
symmetric operator, zero off its finite **energy** band.
No finite-dimensionality or spectral affiliation is used.

By expanding the commutator of $N_i^m$ with $Y_i$ in time
commutators and using (11),
$\|[N_i^m,Y_i]\psi\|\le C_m\|N_i^m\psi\|$. Differentiation
of the squared graph norm and symmetry then give
$$
             \|N_i^m e^{itY_i}N_i^{-m}\|\le e^{C_m|t|}.            \tag{12}
$$
The group preserves the smooth domain since each cutoff is
bounded in energy. If a controlled $B_i$ obeys
$Y_i B_i-\sigma B_iY_i\simeq0$ with $\sigma=\pm1$, the
commutator of $B_i$ with $\exp(-Y_i^2/\gamma)$ is negligible
in this same sense at every fixed $\gamma>0$. Indeed Duhamel's
formula for
$e^{itY_i}B_i-B_i e^{i\sigma tY_i}$ inserts the error once.
For each output exponent $m$ the bound from some fixed
exponent $s$ is at most
$\epsilon_i|t|e^{(C_m+C_s)|t|}$ with $\epsilon_i\to0$.
Integrate against the even Gaussian
$\sqrt{\gamma/(4\pi)}e^{-\gamma t^2/4}$. Equation (12)
also proves control of the exponential itself. The argument
applies on a second auxiliary two-copy factor.

## 5. Locality errors and a positive contraction

Let $A_i$ be the upper diagonal entry of
$1-\exp(-Y_i^2/\gamma)$ and $Z_i$ the upper off-diagonal
entry of $Y_i$. Functional calculus of the bounded matrix gives
$$
 0\le A_i\le1,\quad A_i\le\gamma^{-1} Z_i Z_i^*,\quad
 \|(1-A_i)Z_i\|\le\sqrt{\gamma/(2\exp(1))}.                        \tag{13}
$$
The first comparison follows from $1-e^{-t}\le t$, the last
from maximizing $|t|e^{-t^2/\gamma}$. The contraction is even.

Use subscripts 1 and 2 for any two spacelike separated translates
of the support of $f$, keeping $i$ implicit. The doubled
operators can act on different auxiliary factors. Original
graded locality gives $\{Y_1,Y_2\}\simeq0$ since the uncut
entries anticommute and the cutoff errors are negligible.
For a scaled real charge $Q$ the entries of
$\{Q,T_2\}$ and $[Q^2,T_2]$ are local variations and
derivatives in the second region. Hence $Y_1$ graded commutes
up to negligible errors with $\{Q,Y_2\}$ and $[Q^2,Y_2]$.
Applying (12) and the Duhamel estimate shows that $A_1$
commutes up to negligible errors with $Y_2$ and both variations.
The graded Jacobi identity now gives
$[[D,A_1],Y_2\}_{\rm gr}\simeq0$ for $D=Q,Q^2$.
Apply the same Gaussian argument in the second auxiliary
factor to get $[[D,A_1],A_2]\simeq0$. In particular
$$
 \{[Q,A_1],[Q,A_2]\}
   =[[Q^2,A_1],A_2]-\{Q,[[Q,A_1],A_2]\}\simeq0 .                  \tag{14}
$$
All error estimates in this paragraph are uniform over
spacelike translates with a fixed support margin. The exact
commutators of the uncut entries vanish there and the graph
bounds are translation invariant. This uniformity also
allows integration against compact translation kernels whose
pairs of translated supports keep that margin.

We first control the low-transfer part without (14). Write
$B_i=X_i(f)X_i(f)^*$ on the smooth domain. By (7) and the
first estimate in (10),
$\langle\Omega_i,B_i\Omega_i\rangle\to0$. For bounded
output energy a fixed integer $K$ larger than the band
suffices, using the vacuum multiplier $\widehat f$ and (7).
The tail tends uniformly to zero by (10). For a nonnegative
Schwartz density $h$ of integral one with compact Fourier
support put $h_R(x)=R^{-4}h(x/R)$. Use, for example, a
normalized squared modulus of a Schwartz function with compact
Fourier support. On the unit band the proof of Curl (3) applied
to the **uncut local** $B_i$ bounds the centered average by
$C_f R^{-1/2}$ for $R\ge1$. In detail, after centering, a shell
of radius $t$ costs at most $C_f\sqrt t$ by the two variations,
division by $t$ and three spatial widths $O(t)$. Sum up to
$C/R$. The bounds on this fixed energy band are common by
(10). The constant at zero is identified in each original
sector by the spacelike average in Curl §1 before taking
the upper limit. On $P_{i,1}$ the quadratic form of
$Z_i Z_i^*$ is dominated by $B_i$ for $L_i>1$, also after
translation. Thus (13) and positivity imply
$$
 \limsup_i\left\|P_{i,1}\int h_R(x)(A_i)_x\,d^4x\,P_{i,1}\right\|
          \le \gamma^{-1}C_f R^{-1/2}.                            \tag{15}
$$
This use of a positive average avoids assuming any exact
locality for a function of the cutoff matrix.

## 6. Summing only a finite range before removing the cutoff

Let $f$ be supported in a double cone of radius $\eta\le1$.
For the next calculation use energy $\eta H_i$, charges
$q=\sqrt\eta\,Q$ and translations by $\eta x$ in the scaled
coordinates of §4. Support now has radius one and the desired
band $P_{i,1}$ ends at energy $\eta$. Smooth $A_i$ with a fixed
real compact smooth translation kernel of integral one, chosen
so that the Fourier transform has modulus at least $1/2$ on all
possible transfers of the unit band in these new units. Call
the smoothed operator $D_i$. It and its time derivative are
bounded by the $L^1$ norms of the kernels, independently of
$f,\eta,\gamma$ and $i$. Put $F_i=[q,D_i]$. On the new unit
band $F_i$ and its adjoint are uniformly bounded as maps out of
the band. Indeed $\|q\psi\|^2\le C\langle\psi,\eta H_i\psi\rangle$
and the output energy of $D_i$ there is bounded using the time
derivative. We need this assertion only on a band. Each fixed
$i$ admits all the domain calculations above.

For a spatial test $u$ and the new unit projection $P$, (14)
and the squared-norm calculation of Curl (2) give
$$
 \left\|\int u(\mathbf x)(F_i)_{\mathbf x}\,d^3\mathbf x\,P\right\|^2
 \le C\|u\|_2^2+\epsilon_i\|u\|_1^2,\qquad
 \epsilon_i\longrightarrow0 .                                    \tag{16}
$$
In the anticommutator of the adjoint and the field use the
unit-band bounds inside a fixed separation ball. Outside,
$F_i^*=-F_i$ on the domain and (14) applies to both integrated
translates. A negligible graph error tends to zero on this
fixed band since the original scaled energy there is at most
$1/\eta$. The constant $C$ is independent of $f,\eta,\gamma$.
The error can depend on all three.

On a smooth four-momentum shell of radius $t$ insert a spatial
cutoff with widths $Ct,Ct,Ct$. The inverse-transform $L^1$
cost is fixed and its squared $L^2$ norm is $O(t^3)$. Use a
finite partition such that on each patch the transfer
component corresponding to one of the four real charge
squares has modulus at least $ct$. This exists because their
null directions span. In
$\{q,[q,D_i]\}=[q^2,D_i]$ the outer charge costs
$C\sqrt{\eta}$ on the desired band and the derivative inverse
costs $C/t$. The four-dimensional patch multiplier has
bounded rescaled cost. Undo the smoothing on the unit band
by a smooth inverse, also at bounded cost. Thus for every
fixed shell $t\le C'\eta$ the upper limit of the compressed
shell of $A_i$ is at most $C\sqrt{\eta t}$.

To see precisely how to stop the sum, choose a compact smooth
Fourier cutoff $\phi$ equal to one near zero. For
$\delta=2^{-m}\eta$ split off the low part with multiplier
$\phi(k/\delta)$, in the new units. The remaining finitely
many annular differences run up to a plateau equal to one on
all transfers of the desired band. Their upper limits sum to
at most $C\eta$. For the low part choose $a>0$ so small that
$\widehat h(a\,\cdot)$ is nonzero on the support of $\phi$.
Factor the multiplier as
$$
 \phi(k/\delta)=
 \frac{\phi(k/\delta)}{\widehat h(a k/\delta)}
                  \widehat h(a k/\delta).
$$
Extend the quotient by zero outside an open set of
nonvanishing. Its inverse-transform $L^1$ cost is independent
of $\delta$. The last multiplier in the coordinates of (15)
is the positive average with $R=a\eta/\delta$. Translation
commutes with the band projection. By (15) the low part has
upper limit bounded by $C_{f,\gamma}(\delta/\eta)^{1/2}$
for all large $m$. First take $i\to\infty$ at fixed $m$,
then $m\to\infty$ at fixed $f,\eta,\gamma$. This proves
$$
             \limsup_i\|P_{i,1}A_iP_{i,1}\|\le C\eta .             \tag{17}
$$
In particular the term $\sqrt{\epsilon_i}/t$ arising in
(16) has never been summed down to zero at fixed $i$.

Take a fixed Schwartz $g$ with $\widehat g=1$ on transfers
of the scaled unit band. For each $\epsilon>0$ and each
$\eta>0$ there is one $f$ supported in the chosen double cone
such that $\sup_i\|(X_i(g)-X_i(f))P_{i,1}\|<\epsilon$.
Here is the uniformity in this density assertion. By (10)
one continuous Schwartz seminorm suffices on this input
band. The forward cone puts all outgoing transfers in the
closed forward cone shifted by $-2e_0$. Tests whose Fourier
transforms have compact support off that set annihilate the
band on the right, for all $i$. Their sum with tests supported
in the open double cone is dense by the one-sided density
argument of Xu D.3 and Curl (20). Explicitly, a continuous
annihilator vanishes on a spacetime box and has transform in
a shifted one-sided cone, up to reflection. Pair with a
spatial test in that box. Modulation gives a distribution
with one-sided time frequency vanishing on an interval.
Boundary-value uniqueness by the one-variable edge-of-the-wedge
theorem gives zero at all times. After a compact time-frequency
cut the spatial Fourier support is compact by the cone, so
spatial analyticity gives zero everywhere. Remove the cutoff
and use Hahn–Banach. This proves the stated approximation,
including uniformity over the sequence.

The bound $G=\sup_i\|X_i(g)P_{i,1}\|<\infty$ follows from
(10). The discarded high output of $X_i(f)P_{i,1}$ tends
to zero by the same estimate. Since
$\|P_{i,1}A_i\|^2\le\|P_{i,1}A_iP_{i,1}\|$, (13) and (17)
give
$$
 \limsup_i\|P_{i,1}X_i(0)P_{i,1}\|
 \le \epsilon+\sqrt{C\eta}\,(G+\epsilon)+
                      \sqrt{\gamma/(2\exp(1))}.
$$
The constant in (17) is independent of the chosen local
approximation. Let $\gamma$, then $\eta$, then $\epsilon$
decrease to zero. This proves (9). All exponential operators
in the proof are functions of bounded matrices in the
individual sectors.

## 7. The common threshold

Let $B_\lambda(x)$ denote the largest norm of a real hook
component compressed through energy $x$ and $G_\lambda(x)$
the corresponding maximum over its first derivatives.
Use the fixed real coefficient $-3\varsigma/8$ and current
convention in Sector (3)–(4) for the selected construction.
For any sequence as in §4, (9) and the charge norm
$O(\sqrt E)$ imply
$$
           B_{\lambda_i}(E_i)/E_i^5\longrightarrow0 .              \tag{18}
$$
The four-spinor calculation in the separate Xu formalization
uses the normalization $3/(4i\kappa\lambda_*)$ with the
Lorentzian Hodge eigenvalue $\lambda_*=\pm i$. We only need
the fixed finite map from the two chirality variations to the
physical components, with its coefficients as in Sector.

We record the uniformity of the small initial test. The
interpolation inequality in Sector (8) uses only the common
coarse shell and gradient bounds. At transfer $t=2^{-2m}x$
it gives
$$
 B_\lambda(x)\le C\{x^5 2^{-3m}+2^{2m}G_\lambda(x)/x\}.
$$
With $x_n=e(1+2^{-n})/2$ and $R_n=2^{l+2n}/e$, $l\ge2$,
the first inequality in Sector (9) gives
$$
 \frac{G_\lambda(x_{n+1})}{e^6}
 \le C 2^{4l+8n}\left(\frac{B_\lambda(x_n)}{e^5}\right)^2
       +T 2^{-44l-40n}.                                          \tag{19}
$$
Indeed take a fixed decay power $M>\max(55,2m_0)$ where
$m_0$ is the common polynomial exponent for $B$ at high
energy. The remainder $C_M 2^{(4-M)l+(8-M)n}$ is bounded
by the displayed one. The lower intermediate band uses
$C R_n^4 B_\lambda(x_n)^2$. In the higher bands the constants
use the same charge test, the fixed support of the point
mollifiers, the graph bounds and the common initial physical
radius. The local identity needs only the fixed support margin
for those mollifiers. Consequently $C,T$ and a radius $r>0$
for $0<e\le r$ are common. This use of Sector §3 precedes
any choice of small initial data.

It follows that there is a **single** $\tau>0$ such that,
in any of these sectors,
$$
 0<e\le r,\quad B_\lambda(e)\le\tau e^5
 \quad\Longrightarrow\quad B_\lambda(e/2)=0 .                     \tag{20}
$$
One proof is the dyadic induction in
[TrialEstimates](../mass_gap_formal_20261227/XuGap/TrialEstimates.lean)
and [UniformShrinking](../mass_gap_formal_20261227/XuGap/UniformShrinking.lean).
For a direct check set $b_n=B_\lambda(x_n)/e^5$ and use the
optimized second inequality in Sector (8). By (19) and
$x_{n+1}\in[e/2,e]$,
$$
 b_{n+1}\le C' 2^{(12l+24n)/5} b_n^{6/5}
              + T' 2^{-(132l+120n)/5}.
$$
If one uses the weakened remainder of (19), take a target
$b_n\le a2^{-12l-24n}$, with $a>0$. The two ratios to the
next target are at most
$C'2^{24} a^{1/5}$ and
$T'2^{24}a^{-1}2^{-72l/5}$. Choose $a$ small, then $l$
large to make both at most $1/2$. Now fix
$\tau=a2^{-12l}$. Monotonicity gives (20). The exponent
24 here permits the weakened high-band remainder.

Suppose there were no common $d>0$ with $2d\le r$ and
$B_\lambda(2d)=0$ for every sector. For every sufficiently
large $n$ choose $\lambda_n$ with
$B_{\lambda_n}(e_{2n}/2)>0$. For any integer $m$ use (4)
on $\sum_{K=1}^m f_K$ and this very sequence. Choose
$n_m\ge m$ increasing with block average below $1/m$,
then $j_m\in[n_m,2n_m]$ with the sum below $1/m$ in sector
$\lambda_{n_m}$. Every fixed $K$ now satisfies the
hypothesis of §4 along the chosen sequence. By (18) and
(20), for large $m$ we have
$B_{\lambda_{n_m}}(e_{j_m}/2)=0$. This contradicts the
choice of $\lambda_{n_m}$ since $e_{j_m}\ge e_{2n_m}$.
This is the diagonal argument of
[LevelSelection](../mass_gap_formal_20261227/XuGap/LevelSelection.lean).

Fix the resulting common $d$. In each sector the local
translation charge and its adjoint vanish between bands
of energy at most $2d$. On input at most $d$ their remaining
outputs have energy transfer at least $d$. The fixed-gap
Schwartz estimate of Sector §3 thus gives both charge tails
tending to zero as the charge radius tends to infinity.
Apply the Ward identity to every fixed local polynomial
vector and use density to get $H_\lambda P_d=0$. The
spectrum condition and vacuum uniqueness give the first
part of (1). A positive timelike momentum below the
claimed mass bound boosts to a forbidden rest energy, and
a nonzero null momentum boosts to an arbitrarily small
positive energy. This proves the sector assertion.

The direct integral of these projections is the projection
onto all translation-invariant vectors. For the joint support,
the forbidden open set $\{p\ne0:p^2<d^2\}$ is null for every
vector measure in each good fiber. A countable subcover of
null neighborhoods suffices in momentum space. Disintegrate
each vector measure on that one open set. The integral is
zero and the full-space support obeys (1). No sector-dependent
choice of the excluded interval remains.

## 8. Verification boundary

The [Lean work at 2fe5cc63](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2fe5cc6397f1e093cbd6493701f3c262df72b0dd)
contains the following supplementary results relative to the
main input. Each module was checked individually at Lean 4.19.0
trust zero and its public declarations checked against the
existing audit function. The 36 reports used only the usual
propositional extensionality, choice and quotient axioms.

| Lean source | Git blob |
|---|---|
| [LevelMean](../mass_gap_formal_20261227/XuGap/LevelMean.lean) | c6282005df97b1f960add466465571910c825a5f |
| [LevelScale](../mass_gap_formal_20261227/XuGap/LevelScale.lean) | 91f23d2a170159883d72f1ab42f2e0bcba6e0c46 |
| [LevelSelection](../mass_gap_formal_20261227/XuGap/LevelSelection.lean) | 11081fd4cc56ee4a2980b1f50c348afd68dfcc6e |
| [LevelIntegral](../mass_gap_formal_20261227/XuGap/LevelIntegral.lean) | 9505935b394b25c3cb267df8a6a4c0f6e6328e60 |
| [UniformShrinking](../mass_gap_formal_20261227/XuGap/UniformShrinking.lean) | 75808ba5ca3fb81b96f1ccf4bbfac21b01207554 |
| [TrialEstimates](../mass_gap_formal_20261227/XuGap/TrialEstimates.lean) | 1be9f79fd52327b8943905e0f8d0f1b93a2aa0e0 |
| [CommonWard](../mass_gap_formal_20261227/XuGap/CommonWard.lean) | e6fd3101f5d5ae74020cc381cbf7b779d967fa8c |
| [IntegratedSupport](../mass_gap_formal_20261227/XuGap/IntegratedSupport.lean) | 054aa2623f99d3580b8746c6981b5185df562091 |
| [SpinCube](../mass_gap_formal_20261227/XuGap/SpinCube.lean) | 0585a154885b83edcf364a59ce9ecb6fcbd43174 |

The block operations, factorial scale, countable diagonal,
dominated integrals and sums, spinor matrix bound, transfer
rescaling, sector-independent smallness tolerance and final
spectral implications are formal subresults. In particular
the lift in CommonWard is a hypothesis, addressed analytically
in §§4–6 here. The code for the Ward conclusion takes the
Ward and spectral identities as inputs. IntegratedSupport
takes the direct integral formula as an input. The analytic
hypotheses, the field identifications, the averaging estimate
on the actual boosted smears and the graph and locality
estimates have not all been composed in Lean. No credit
for H1 or construction grade change is requested.

The independent four-probe reconstruction at
[c50b95f3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c50b95f3f342cbcc7f6f8880c602582c2d0941bd)
gave the same coefficient for $\lambda_*=i$. The branch uses
the broader physical implementation of
[PR 1090](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1090)
with its reflected transfer. The alternative is preserved in
history only.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 27 December 2026 UTC.
