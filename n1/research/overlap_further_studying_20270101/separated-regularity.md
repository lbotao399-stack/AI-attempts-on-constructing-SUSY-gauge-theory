# Uniform regularity away from coincidence before the period limit

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Work with the massless four-AP schedule.
The inputs are the estimates in
[Expansion §§2–5](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md),
[Energy norm §2](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md),
[Operators §§2–3](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md)
and their cited construction, including fixed-period reflection.
We use them before taking the last limit. We give details because
smoothness of the four-space limit alone would give no bound on the
tail of a sequence of tori.

## 1. Statement

On the selected torus of side $L$ after removing the cutoff, take
any two fixed even fields of weight three, including the two
calibrated mass marks. Uniformly bounded vectors at the common
reference may depend on $L$. Write $C_L(x-y)$ for their two-point
function on disjoint supports, first centered. In our applications
the singleton readings vanish by the axial selection. In general
one can add back uniformly bounded constant one-point functions.

For every $m$ there are finite $C_m,K_m$ independent of $L$ such that
the distribution is smooth off the diagonal and
\[
 \max_{|\alpha|\le m}|\partial^\alpha C_L(z)|
       \le C_m\min(1,|z|_{\rm per})^{-K_m}.                         \tag{1}
\]
Distances below can use the periodic maximum norm. No particular
power in (1) is asserted. In particular all derivatives converge
locally off coincidence if the underlying fields converge weakly
there. This follows by compactness using (1) one order higher.

We use translation covariance of centered fields, including the
extended list in [Short (3)–(4)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).
Indeed on disjoint supports centering removes every scalar
single-label choice, and all higher contacts vanish there.
The proof for the extended list is the same microscopic translation
of the unmasked labels on the profiles and their profile derivatives
as in [Translations §§1,3](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
Their vector coefficients at fixed reference are independent of
the translation. One can pass to any real translation at fixed
period by the compact smooth test bounds. The argument does not
translate an auxiliary variable attached to one coarse grid root.

## 2. A one-label estimate with a fixed spectator cost

Take two small boxes with centers at distance at least $100\eta$,
radii at most $\eta$ and $0<\eta\le\eta_0$ sufficiently small.
We allow enlargements by another $\eta$. Let $W$ be the second
field on a smooth test $g$ in the second box. For $x$ in the first
box take the first field $A$ on $\phi^{r,x}=r^{-4}\phi((\cdot-x)/r)$.
At an interior level $q$ from Expansion (7) put $a=a_q$. Thus
$r\le a\le r^{1-o(1)}$ as $r\downarrow0$. Let $\psi$ have integral
one and use the analogous notation $\psi^{a,x}$. The two shapes
range over fixed bounded smooth families with fixed compact supports.
Choose $r$ sufficiently small in terms of the families and the
integer order $u\ge3$, with $M_{0,q}\ge C\eta^{-4}$ and supports
inside the allowed enlargements, also for the short cluster.

There is a vector $D$ through weight $u$, common to the first
box, such that
\[
 \left|\operatorname{cov}_L(A(\phi^{r,x}),W)
         -\operatorname{cov}_L(O(D;\psi^{a,x}),W)\right|
       \le C_u\eta^{-K_u}r^{u-3}\|g\|_{C^j},\qquad |D|\le C_u r^{-1}.
                                                                    \tag{2}
\]
Crucially $j$ is fixed independently of $u$. Constants below
may depend on the shape families. No smoothness of $D$ as a
function of scale, period, shape or placement is needed.

Here are the details of (2).

* Use the common link planes of side $1/2$ of Energy norm,
  Lemma 1. Place the first center $x$ at the **same** point
  $o\in\Lambda_q$ for each test, translating the spectator too.
  One can choose $o$ so all the translated spectator supports
  lie in one other cell with both margins at least $c\eta$.
  In a coordinate of separation, for circular distance less than
  $1/2$ put one face between the two centers with margins, avoiding
  the other faces for the second center. More explicitly the offsets
  separating them have length the distance modulo the cell spacing
  in this case, and losing $10\eta$ around the two residues suffices.
  At distance at least $1/2$ they cannot share a cell. In each other
  coordinate simply avoid the two residues. Rounding costs $O(a)$.
  Take $\eta_0$ small and $a\ll\eta$. This is a translation of
  the two centered physical tests. The subsequent expansion is
  always made at the chosen grid position.
* Apply the one-label construction in the proof of Expansion (20)
  with order $u$. In thin coordinates the sum of the absolute
  prefactors costs at most $C_\delta a^{-3-\delta}$ for any small
  fixed $\delta>0$ by the inverse column bound there. The change
  back on each component of weight $v\ge3$ costs at most
  $C_\delta a^{v-\delta}$ including the profile volume. These
  bounds are uniform before the period limit by the column
  estimates, using the finite-period matrices of Short (4).
  The tuning of Expansion (14) costs $\Xi_q^C=a^{-o(1)}$. It
  works uniformly on the stated output family since the finite
  moment map there is unipotent with bounded entries and inverse,
  and the profile seminorms are bounded. This gives the stated
  rough bound on $D$. Choose the coefficients at fixed $L$ on
  a further cutoff subsequence for this particular local test,
  as at the end of Expansion §3. They are independent of $g$.
* For the error apply the chessboard inequality at this period,
  as in the proof of Operators (17). In the first filled cell use
  Energy norm (8),(12) on the copies of the short residual at $o$.
  Reflection copies are valid short clusters by Energy norm,
  Lemma 1. The root costs at most
  $C_u\eta^{-K_u}\Xi_q^C M_{0,q}^{-u-1+3/200}$.
  In the other filled cell use Operators (11) with dimension
  **three**, giving $C\eta^{-K}\|g\|_{C^j}$ with $j$ of that
  proposition for three. This separate use is why increasing
  the tuning order costs no extra spectator derivatives.
  The root of the volume exponential is constant in each case.
  Empty cells have value one. Apply also the individual bounds
  to center the two factors, removing the unknown scalar of the
  residual. Combining with the thin prefactors and $a\le r^{1-o(1)}$
  gives (2) for fixed $u$ and sufficiently small $r$. Finally
  translate back both physical terms of the covariance difference.
  This last operation is legitimate even if the coefficients that
  would have been obtained by a new tuning there are different.

In the same boxes, by Operators (17) before its last limit,
a pair of centered fields through any fixed weight has a bound
$C\eta^{-K}$ times a fixed product of smooth seminorms. Profile
derivatives in the extended list increase the seminorm by at most
the order of those derivatives. We use this weaker observation
for the output of (2).

## 3. Cancelling one Fourier mode to arbitrarily high order

Use smooth cutoffs $f,g_0$ in the boxes, equal to one in smaller
boxes about the centers, with every derivative of order $j'$ at
most $C_{j'}\eta^{-j'}$. We claim that the Fourier transform in
both boxes of the localized centered distribution satisfies
\[
 | \operatorname{cov}_L(A(e^{ipx}f),W_0(e^{ip'y}g_0))|
       \le C_b\eta^{-K_b}(1+|p|+|p'|)^{-b}                          \tag{3}
\]
for any $b>0$, with $W_0$ the second field. Work on the local
lifts, using ordinary Fourier transforms. Exchange the two
marks so that $w=|p|\ge |p'|$. Bounded $w$ and even
$w\le C_b\eta^{-6}$ cost only a power of $\eta^{-1}$ by
the preceding smooth estimate. For larger $w$ take $r=1/w$
in (2), increasing $C_b$ as necessary. In particular the
scale and support conditions there hold. Choose $u>b+3+j$.
The integral of the error of (2) against $e^{ipx} f(x)\,dx$
is within (3) for $g=e^{ip'y}g_0$.

Choose a compact smooth $\rho$ of integral one with all moments
of degrees one through $h-1$ zero, by taking a linear combination
of $h$ different dilations of one bump and solving the Vandermonde
system. Put $\phi(v)=e^{irp\cdot v}\rho(v)$. The integrated input
profile is
\[
      (\phi^{r,0}*(e^{ip\cdot}f))(z)
         =e^{ipz}\int \rho(v) f(z-rv)\,dv.
\]
Its difference from $e^{ipz}f(z)$ in $C^j$ costs at most
$C_h\eta^{-h-j}w^{j-h}$ by Taylor's formula, so the original
pair estimate absorbs this difference for $h>b+2j$.

For the output use a fixed unit-integral compact smooth $\psi_0$
and set
\[
        \psi=(1+(aw)^{-2}\Delta)^H\psi_0 .
\]
Here $\Delta=\sum\partial_i^2$ acts in the shape variable.
Since $aw\ge1$ this is a bounded family for fixed $H$, and
the integral is still one. After integrating the output in
(2), the test is
\[
 \psi_0^{a,0}*
       \left[e^{ip\cdot}
          \left(\frac{2i p\cdot\nabla+\Delta}{w^2}\right)^H f\right].
\]
For the two fixed smooth seminorms at order $u$, enlarged to
a common $j_u$, this costs $C_{H,u}\eta^{-K_{H,u}}w^{j_u-H}$
on the first factor, and the other costs at most
$C_u\eta^{-j_u}w^{j_u}$. Pick $H>b+2j_u+1$ to absorb also
$|D|$. All orders were chosen before the final scale threshold.
This proves (3).

Fourier inversion in eight variables with $b>8+m$ gives (1),
choosing $\eta$ a small fixed multiple of the truncated distance.
The proof used neither identification of finite-period null fields
with four-space null fields nor a convergence rate in $L$.
