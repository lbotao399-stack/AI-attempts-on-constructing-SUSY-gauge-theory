# The separated four-mode integral at the bulk pressure of the sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Task overlap-adjoint-20261205, C14, C18 and Xu U14–U16.
Li Botao, operator. OpenAI Codex GPT-6 /root.
Input 0ab3e786a9200e51f39f6824dca13e433754728c and [Open](gap_open_pressure_dec28.md)
at blob 84099954e3c1253f2c8cb45217a683b36c28fde5.
A written result for the interacting original finite integrals. No grade change.

## 1. What is compared

Use Open §§1–2 throughout. In particular $n$ is even, $V=n^4$,
$\beta/\log n$ is in a fixed compact subinterval of $(0,\infty)$,
$\ell=1+\log\beta$, $u=1/\beta$ and $X=A$ or $P$.
All estimates hold for all sufficiently large such $n$.
Use $f_1,f_2$ continuous nonnegative on the unit torus,
each positive somewhere, with disjoint supports.
Sample at $x/n$ in both geometries. Write $p_X$ for the oriented
vacuum Pfaffian and $B_X$ for the coefficient of the two
centered plus bilinears with these profiles, **before** multiplying
by a common squared source scale. Keep the single full Majorana field.
Let
$$
 Z_X=\int p_X\,d\mu_X,\qquad J_X=\int B_X\,d\mu_X .
$$
Thus the normalized separated pair in this convention is
$r_s^2 J_X/Z_X$ at real common scale $r_s$.
Our results at fixed profiles are
$$
\boxed{
 g+c(1)-\Delta-C\ell^{17}/\beta^2
 \ \le\ \frac1V\log I_X
 \ \le\ g+c(1)+C\beta^{-5},\qquad I_X\in\{Z_X,J_X\}.
}
 \tag{1}
$$
Here $g,c,\Delta$ are the actual finite pure and clipped T integrals
of Open (1) at the same $\beta$. Thus the largest log ratio between
any two of these four integrals is at most
$V(\Delta+C\ell^{17}/\beta^2)$. In particular by Open (8),
$$
 \left|\log(J_X/Z_X)\right|+
 \left|\log(Z_P/Z_A)\right|\le C V\ell^K\beta^{-9/5}.
 \tag{2}
$$
The comparison of P with A here is at **equal fine side**. The
profile region need not be averaged over translations. The two
original integral laws retain their different spin and magnetic
conditions. Restoring the face scalar multiplies each integral
by $W_\beta(1)^{6V}$.

The significance of (1) is the lower bound. $B_X$ can contribute
only on a zero set of the vacuum Pfaffian. Positivity at a single
smooth field gave a log loss of order $V\log n$ in Smooth (7).
Here the loss per site tends to zero and is smaller than the first
order $1/\beta$. The construction sends an untwisted family of
positive pure integral into a charged sector in the desired geometry.
The change of variables and the low singular determinant must both
be controlled at this precision.

| Input at the stated commit | Blob | Use |
|---|---|---|
| [Smooth](gap_smooth_quartet_dec28.md) | 2a3baf771ebfb7bdcc44809273e2c46274d14792 | §§1–5, both seeds, positive count and profiles |
| [Pair inputs](gap_pair_inputs_dec28.md) | afb81c9d3287a364fa3ff5699e196641d5ac8dad | §§1–4, exact ordered coefficient and sign |
| [Quartet](gap_quartet_mass_dec28.md) | c07f2b9a2f32e6bf139acf5e22071f82b3ceb3fc | §§1–2, reduced Pfaffian and positive mixed trace |
| [Magnetic](gap_magnetic_inputs_dec28.md) | 94f95dac8c475b25386e8d915a55026a9ed8bd21 | §§1–2, seams, lifts and the flat magnetic vacuum |
| [Corner](../overlap_adjoint_20261205/overlap_corner_frames_dec19.md) | f405c5b4d06bda85909e1791ebc967c15b11c059 | §§3–4, precedent for frame differentials and radial clipping |
| [Separation](../overlap_adjoint_20261205/chiral_bilinear_separation_law.md) | 8293366e08570ef85a84c8eb35f9a8f85281594c | Earlier thermal pressure comparison (3) |
| [Pair](gap_twisted_pair_dec27.md) | 0f4334c04f2629329b591f6da73ff810f4751549 | Exact target (2)–(4), outside the present precision |

On a pure plus kernel of dimension four,
$$
 B_X=R\big((\tau H_{f_1})(\tau H_{f_2})-\tau(H_{f_1}H_{f_2})\big),
 \qquad \tau=\operatorname{Tr}_{\mathbb C}/2 .
$$
Here $R$ is the product of square roots of all nonzero singular
values, and $H_f$ is multiplication by $f$ compressed to the kernel.
The mixed trace is in $[0,2\|f_1\|_\infty\|f_2\|_\infty]$.
The coefficient vanishes at other kernel types. In particular
$$
 0\le p_X\le C_X,\qquad 0\le B_X\le
               2\|f_1\|_\infty\|f_2\|_\infty u^{-2}C_X .
 \tag{3}
$$
The upper bound of (1) follows from Open (2), absorbing the
logarithm of the polynomial factor. The expression for $B_X$ by
undivided Pfaffian coefficients, valid before any rank separation,
will be used in the proof of the other direction.

## 2. Inserting the bundle while retaining the link measure

Use $F_X$ for the chosen density $p_X$ or $B_X$.
In the first case choose the flat seed $U^0$, identity on A and
the two constant seam transitions of Magnetic on P. In the second
case choose the charge-one seed of Smooth in the stated geometry.
In a fixed frame we have
$$
 \max_\square|1-z_\square U^0_\square|\le Cn^{-2},\quad
 |1-U^0_e|\le C/n\quad(e\notin S),\quad |S|\le Cn^3 .
 \tag{4}
$$
Here $z_\square$ is the prescribed central correction, one on A.
Indeed in the clutched ball change trivialization across a fixed
sphere in the overlap region and choose the ordinary fundamental
frames consistently on either side. Edges crossing the sphere
are contained in a shell of width $O(1/n)$, hence number $O(n^3)$
by enlarging the shell by one lattice cube. Include the periodic
cuts in $S$. Everywhere else ordinary bounded local connection
coefficients give the individual link estimate. The plaquette
estimate uses telescoping frame changes, including at the sphere.

Let $\mathcal U,h$ be the domain and frames of Open (3). Work at
first on the entire family of **independent** link variables $U$.
For each initial point of an exceptional edge, cover the possible
$h_x$ by closed balls of radius $\beta^{-2}$, and take one joint
choice of centers $\bar h_x$ of largest $C_A d\mu_A$ mass on
$\mathcal U$. This defines a compact subdomain $\mathcal V$ with
$$
 \int_{\mathcal V} C_A\,d\mu_A
 \ge e^{-C n^3\ell}\int_{\mathcal U} C_A\,d\mu_A .
 \tag{5}
$$
There are at most $\exp(Cn^3\ell)$ choices. For $e=(x,y)$ write
$$
 L_e=
 \begin{cases}
 \bar h_x U^0_e\bar h_x^{-1} & e\in S,\\
 h_x U^0_e h_x^{-1} & e\notin S ,
 \end{cases}
 \quad
 Y_e=\log\left((U_e^0)^{-1} h_x^{-1} L_e U_e h_y\right),\quad
 T_z(U)_e=h_x U^0_e\exp(zY_e)h_y^{-1}.
 \tag{6}
$$
For real $z$ these are ordinary link variables. The principal
logarithms satisfy $\max_e|Y_e|\le C\ell^4/\sqrt\beta$: on $S$
the frozen conjugation adds at most $2\beta^{-2}$ to the framed
chord. At zero the seed is exact up to a periodic rotation, even
at the exceptional edges. At one the image is $L_e U_e$ with
**constant** left rotations on $S$. Freezing just the endpoint
value at $z=1$ avoids taking a large derivative of a seam rotation,
while preserving the exact four-mode reading at $z=0$.

For every $t\in I=[1-\beta^{-10},1]$ the map $T_t$ is one-to-one
on $\mathcal V$. Indeed undo the fixed left translations on $S$
in the output. In the ambient product of quaternion spaces the
resulting map is the identity plus a displacement with Lipschitz
constant at most
$$
                   C\sqrt\beta\,(1/n+\beta^{-10}).
 \tag{7}
$$
At one, on a regular edge, subtract $U_e$ to get
$h_x(U^0_e-1)h_x^{-1}U_e$. This gains $1/n$ in the difference
between any two inputs by (4) and Open (3). At other $t$, the
additional factor $\exp(tY)-\exp Y$ and its first derivative in
$Y$ are $O(\beta^{-10})$ uniformly on the small ball of logarithms.
Every factor in the logarithm and the logarithm itself have bounded
Lipschitz constants up to the frame bound $C\sqrt\beta$. This proves
(7), also across disconnected parts of the domain.

The same estimates hold for differentials on the domain, using the
frame formulas on an open neighborhood. In right-translated tangent
coordinates (7) bounds the deviation from the identity up to a
fixed factor, since the displacement itself is $O(1/n+\beta^{-10})$.
The absolute log Haar Jacobian is bounded by $C V\sqrt\beta\,
(1/n+\beta^{-10})$ by the trace series in maximum norm on the
$12V$-dimensional real tangent space. The removed constant translations
preserve Haar. The change-of-variables formula applies by a countable
cover by inverse-function neighborhoods and disjoint partition,
using injectivity on $\mathcal V$ for disjoint images.

Every corrected square of $T_t(U)$ is close to one by (4) and (6),
including all cuts. The same holds for ordinary input squares by
Open (3). Thus the collar has bounded log derivative throughout
the required neighborhood. Away from the at most $C n^3$ faces
incident to $S$, the square change is $O(1/n+\beta^{-10})$ and
the log face change is $O((1+\beta)(1/n+\beta^{-10}))$.
At exceptional faces the two log weights cost at most $C(1+\beta)$.
The same scale suffices for comparing clips. The Wilson kernel
difference has trace norm at most $C V(1/n+\beta^{-10})$, by
summing over bounded-size hops and charging all spin-seam changes
to $S$. Both Hermitian kernels have absolute gap $1/\sqrt2$ or
larger. Subtract the resolvents at $\mathrm i s$ before integrating
the sign. This multiplies the trace-norm bound by at most
$\pi^{-1}\int_{\mathbb R}(1/2+s^2)^{-1}ds$.
The sum of absolute ordered singular-value changes is bounded by
the trace norm of the half-overlap change, as in Spin §1 cited by
Open. Clipping costs a further $1/u$.

Consequently for any nonnegative measurable $\psi$ on the output
and every $t\in I$,
$$
 \int\psi\,C_X\,d\mu_X
 \ \ge\ e^{-C V\beta^{-6}}
       \int_{\mathcal V}\psi(T_t(U))\, C_A(U)\,d\mu_A(U).
 \tag{8}
$$
Only the inputs on the right are restricted. The inequality also
holds with both clips removed. There is no transfer of a partition
function between different topological sectors in this step.

## 3. Removing the clip in the presence of the four missing directions

Fix an input in $\mathcal V$. Use the frame of (6), so the links
are $U^0_e\exp(zY_e)$. This rotation leaves the physical
coefficients, clip and face products invariant. A general test
$\psi$ in (8) stays at the original output field. We use only
an invariant event there in §4. Let $A(z)=\Gamma D(z)$ in this frame and set
$D_*=C_*\ell^4/\sqrt\beta$, with a sufficiently large fixed $C_*$.
On a neighborhood of $|z|\le4$ one has a holomorphic extension with
$$
                       \|A(z)-A(0)\|\le D_* .
 \tag{9}
$$
Use the complexified adjoint and inverse backward links. Each hop
changes by $O(\max|Y_e|)$ on this disk, uniformly for unitary
seed transitions. Use for the Wilson kernel the rectangle of real
endpoints $1/3,14$ and imaginary endpoints $\pm1$ in the Riesz
projection onto the positive spectrum. The seed is Hermitian with
absolute spectrum within $[1/\sqrt2,13]$. The resolvent identity
and Neumann series prove (9) for the extended sign defined as twice
the projection minus identity. On the real segment from zero to
one this is the actual sign and all links are admitted, by (4)
and the logarithm bound. Charge skewness continues by holomorphy.

Write $F(z)$ for the holomorphic coefficient extending $F_X$.
For the pair this is the ordered expansion in Pair inputs §2.
It contains at most $C V^2$ terms with bounded profile and
spin factors, each the Pfaffian of a principal submatrix of $CD(z)$
omitting $j=0,2$ or $4$ slots. In fact this follows immediately by
expanding the two factors $c_p\lambda_0\lambda_1-1$ on distinct
lines in the top coefficient. This extension uses no moving kernel
basis and no analytic continuation of a positivity condition.

At $z=0$ the kernel has dimension $a=0$ for the vacuum seed and
$a=4$ for the charged seed. With $\sigma_i$ in increasing order,
$$
 \#\{i:0<\sigma_i(A(0))\le s\}\le C V s^4,\qquad
 F(0)\ge c\prod_{i>a}\sigma_i(A(0))^{1/2}.
 \tag{10}
$$
For $a=4$ these are Smooth §§4–5 with the prescribed profiles.
For $a=0$ the commuting adjoint seams diagonalize in color.
On A every color has the four half shifts. On flat P every color
has a half shift in at least one of directions 1,2. The free symbol
has one zero with singular value comparable to $|p|$ near zero,
and is bounded below elsewhere. Counting grid points gives
$C V(s+1/n)^4$ and there are none below $c/n$. This proves the
first inequality. The second is equality with $c=1$ for the vacuum.

Use the orthogonal spectral splitting of Hermitian $A(0)$ at
absolute value $4D_*$, with low dimension $k\le a+C V D_*^4$.
For brevity write $d=D_*$. In this fixed basis let
$$
 H=A_{22}(z),\quad S_0=A_{11}-A_{12}H^{-1}A_{21},\qquad
 A(z)=
 \begin{pmatrix}1&A_{12}H^{-1}\\0&1\end{pmatrix}
 \begin{pmatrix}S_0&0\\0&H\end{pmatrix}
 \begin{pmatrix}1&0\\ H^{-1}A_{21}&1\end{pmatrix}.
$$
Thus $s_{\min}(H)\ge3d$, $\|S_0\|\le6d$ and each shear has norm
at most $4/3$, differing from identity by rank at most $k$.
Here and below use determinant one for an empty block. The
following bound holds for **every** deletion count $0\le j\le12V$,
including the count chosen by clipping,
$$
       \prod_{i>j}\sigma_i(A(z))
       \le (4/3)^{2k}\,|\det H|\,(6d)^k (3d)^{-j}.
 \tag{11}
$$
Indeed take the exterior power of degree $12V-j$. For each shear,
at most $k$ singular values exceed one by restriction to the kernel
of its difference from identity. Thus all exterior norms are at
most $(4/3)^k$. For the diagonal middle factor, omitting $l$ slots
from the small block costs $(6d)^{-l}$ against its upper product,
and omitting $j-l$ high slots costs at most $(3d)^{-(j-l)}$
against the high determinant. Maximize over $l$. This keeps the
cost proportional to the dimension of the low space.

Set $Q(z)=|\det H|^{1/2}(6d)^{k/2}$. As $u\le3d$,
$$
 C_X(T_t(U))^2=\max_{0\le j\le12V}
            u^j\prod_{i>j}\sigma_i(A(t))\le(4/3)^{2k}Q(t)^2 .
 \tag{12}
$$
Every principal minor of $CD(z)$ of size $12V-j$ has modulus
bounded by the corresponding exterior norm of $A(z)$, since
$C,\Gamma$ are unitary. Squaring the Pfaffian of each such
principal block and using (11) gives
$$
            |F(z)|\le C(1+V)^2 d^{-2}(4/3)^k Q(z).
 \tag{13}
$$
This is the step where the marked and empty integrals differ.
It would be invalid to estimate a marked coefficient by a constant
times the field's unclipped vacuum.

The holomorphic function $\det H$ has no zero in the disk.
Choose a holomorphic square root and divide $F$ by that root
times $(6d)^{k/2}$, then by the constant
$C(1+V)^2 d^{-2}(4/3)^k$ in (13), enlarged to at least $(4/3)^k$.
The result $h$ satisfies $|h|\le1$ on the disk. At zero the high
determinant cancels in (10). Each exact zero omitted from (10)
gives a favorable factor $(6d)^{-1/2}$. The remaining loss is
bounded by
$$
 \sum_{0<\sigma_i(A(0))\le4d}\log(6d/\sigma_i(A(0)))
 \le\int_0^{6d} C V s^4\,\frac{ds}{s}\le C' V d^4 .
$$
The polynomial prefactor costs $O(\log V+\ell)=o(Vd^4)$. Thus
$-\log|h(0)|\le C V d^4$. By (12), on the real interval
$$
             F_X(T_t(U))/C_X(T_t(U))\ \ge\ |h(t)| .
 \tag{14}
$$
The sign of the coefficient on the whole real interval is needed
here. It is supplied by Pair inputs §3, independently of any
assumption on the index modulo four.

## 4. A common good event, and the cost still left

Jensen's disk formula at radius $7/2$ bounds the number of zeros
of $h$ through radius three by $C V d^4$, counting multiplicity
(use a nearby radius missing zeros if necessary). Choose a radius
$R\in(2,3)$ missing all zeros. Divide out each zero $\zeta$ in
this smaller disk using $R(z-\zeta)/(R^2-\bar\zeta z)$.
The quotient has modulus at most one and its negative log modulus
is nonnegative harmonic, bounded at zero by $C V d^4$. Harnack
gives at most three times this bound on $[0,1]$.
Each removed factor has modulus at least
$|t-\operatorname{Re}\zeta|/4$ there. Its negative log averaged on
$I$ is at most $C+10\log\beta$ by integrating the centered
logarithm over an interval of length $\beta^{-10}$. Hence
$$
             \mathbb E_{t\in I}[-\log |h(t)|]
                      \le C V\ell^{17}/\beta^2 .
$$
This bound is pointwise in $U$. It also applies to any fixed
finite family of profile pairs together, using the same seed.
Indeed the lower bounds on their seed mixed traces can all be
imposed by taking the largest fine-side threshold. Add the
nonnegative log costs, then use Markov. By (14), for at least
half of $I$ every chosen reading obeys
$$
                F_X(T_t(U))\ge
                   \exp(-C V\ell^{17}/\beta^2)\,C_X(T_t(U)).
 \tag{15}
$$
This simultaneous assertion is for charged readings together or
for the empty reading separately, with the corresponding seed.

Let $E_X$ be the positive gauge support where (15) holds for
the chosen readings, expressed directly on the output fields.
This is measurable by the continuous finite coefficients on the
open support. There is no need to choose the analytic square roots
or the zero radii measurably over the input. Take $\psi=\mathbf1_{E_X}$
in (8), average over $I$ and use (5) and Open (3). This gives
$$
           V^{-1}\log\int_{E_X} C_X\,d\mu_X
                  \ge g+c(1)-\Delta-C\rho ,
 \tag{16}
$$
as $n^{-1}\ell+\beta^{-6}+V^{-1}=o(\rho)$.
Integrating (15) proves (1). In the charged case all fields in
$E_X$ have exactly four plus zero modes by Pair inputs (5).
For this same set use (8) without clips. In (5) replace
$C_A\,d\mu_A$ by $d\mu_A$ and choose the frozen centers to maximize
pure gauge mass, retaining the face weights. The threshold in (15) is uniform over the
centers, so $E_X$ is unchanged. This gives the additional bound
$$
     e^{-C V\rho}\ \le\
                \frac{\mu_X(E_X)}{\int d\mu_X}\ \le\ 1
 \tag{17}
$$
by Open (2) at $q=0$. It also gives
$|V^{-1}\log\int d\mu_X-g|\le C\rho$. This lower bound on a
bare-gauge event requires no thermal signed-moment estimate (8)
of Open. In the charged case its probability under the actual
massless vacuum is exactly zero.

There is also a change-of-measure consequence. Write $\mathbb P_{g,X}$
for the normalized gauge-only law, $\nu_F=F_Xd\mu_X/I_X$ for the
corresponding probability normalized by **its own** integral.
For fixed $p>1$, (1), (3), and Open (2) give
$$
 \begin{aligned}
 0\ \le\ \frac1V\log\mathbb E_{g,X}
       \left(\frac{d\nu_F}{d\mathbb P_{g,X}}\right)^p
 &\le c(p)-p c(1)+p\Delta+O_p(\ell^{17}/\beta^2)\\
 &\le C_p\ell^K\beta^{-9/5}.
 \end{aligned}
 \tag{18}
$$
The first inequality is Jensen. For the upper bound the numerator
is $(\int d\mu_X)^{p-1}\int F_X^p d\mu_X$, with denominator $I_X^p$.
Open (8) cancels the linear terms. Thus exponentially rare events
under the normalized gauge-only law transfer by Hölder with an
explicit overhead at this scale. This does not give absolute
continuity of a charged marked law relative to the massless sea.

The common source factor in Pair (2) adds exactly $2\log|r_s|$ to
the logarithm of $J_X/Z_X$ when $r_s\ne0$. Even if this log cost
is only $O(\log n)$, the present $V\ell^K\beta^{-9/5}$ error is
unbounded on the stated trajectory. Pair (4) needs bounded errors
in the **unscaled logarithms** after the actual scalar compensation
and source normalization. Neither taking a pressure limit nor
taking the ratio of two normalized event probabilities supplies
that estimate. In particular this calculation proves no nonzero
continuum condensate, period comparison of the local readings,
or mass gap.

## 5. Verification

At this revision the [test program](check_gap_charged_pressure_dec28.py)
(blob 159f7f0f7763a0a0351a95d3efd0f49d4874ff23) was run from the
repository root with NumPy 2.3.5 using

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error n1/research/mass_gap_20261227/check_gap_charged_pressure_dec28.py
~~~

It passed 211,378 exact and numerical checks in 32 groups. The
integer tests cover all internal and crossing faces in reflected
tilings of sides four and six, both magnetic transitions, clamped
meetings and coarse joins. The rational tests check the Cauchy and
density formulas on finite samples. Floating-point checks include
the tangent Jacobian of a frame-dependent four-link example,
the side-two Wilson matrices with A, P and T seams, the reflected
open polynomial and a skew matrix model with up to four zero slots
and complex perturbations. In particular the deletion test crosses
the dimension of the low block. These tests cover conventions and
finite examples only. Both pressure estimates, their analytic
inputs and the link changes of variables are written proofs.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
