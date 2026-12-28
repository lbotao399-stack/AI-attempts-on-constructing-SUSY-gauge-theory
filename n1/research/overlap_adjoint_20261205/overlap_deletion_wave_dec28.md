# Reading the actual gluino wave on the finite antiperiodic mesh

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **f9433a47e12cd92df7b35e210f1693d0f94c918f**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Paths §§1 and 5](overlap_deletion_paths_dec28.md)
  **3308648c375533967c902e642faf16c92fb9cc40**.
* [Pole §§1 and 3](overlap_window_pole_dec25.md)
  **4aeccfbd196154aa6a6885ee2e334b5fca5e0674**.
* [Loop §§1–2](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.
* [Elimination (5) and §4](overlap_window_step_dec25.md)
  **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**.
* [Rectangular (2), (5)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Spin history (1)–(7)](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary history §§1–3](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Step (1)–(7) and §3](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Common §§1 and 3](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Integration §§1–5](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Normalization §§1–3](overlap_order_normalization_dec26.md)
  **6b5b14e9c0e6589d5c0e25181db3a5b9460f3299**.
* [Regular (1)–(4)](overlap_channel_regular_dec27.md)
  **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
* [Wave (2)–(6)](overlap_occupied_wave_dec24.md)
  **98e52052436fd601bd05b5449c38bdfced0c89c0**.
* [Inherited §§1–2 and 4](overlap_occupied_inherited_dec24.md)
  **69098102f891afa35f8f070a4ebdbe44ab4218f6**.
* [Components §§1–5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Lifts §§1–2](overlap_occupied_lifts_dec24.md)
  **fe1f110e8e3131c4253062172201c54d73afc2d4**.


## 1. A test with both signs

Take the physical tori of Common on the selected history.
Use $n_s$ for their side in sites at level $s$ and
$J_s,x_s,t_s,S_s,h_s,b_s$ in the notation of Regular §1.
Here $S_s$ is the factor in the weak radius $t_s$,
distinct from a rectangular column $S$. We can take
$n_s\ge x_s^{16}$, increasing the initial common level
of Common §1. Indeed $n_s=n_0 M_{0,s}$, while $x_s$
is affine in $\log M_{0,s}$ and $n_0$ grows exponentially
in $x_0$ at fixed minimum physical period. The estimate
below is needed only on those physical tori.

At a step $s+1\to s$ put $j=J_{s+1}$, $L=L(j)$
and $g=x_{s+1}^{-1/2}$. Write $C'_j$ for constants
including the fixed ratios and other choices before
delay, $p_s$ for the scale polynomial of Regular.
Use the positive excitation part of the **actual**
regular exponent $E_s$ at identity. Call it $W_s$
here, keeping its coefficients at every exterior
degree. Indicators hold at this background. Use the
underlying site slots with their evaluation on the
reference wedge. All scalar entries are omitted.
Keep $\beta_{s+1}$ and the fitted $z_s$ of Step.
We will show that there are real numbers $w_s^{\rm pole}$
with
$$
 \begin{aligned}
 z_s/2&=-b_{X,s}/\beta_{s+1}
       +(w_s^{\rm pole}-w_{s+1}^{\rm pole})/2+\rho_s,\\
 |w_s^{\rm pole}|&\le C'_j S_s^{1/32}/x_s,\qquad
 |\rho_s|\le 1/(x_s S_s^{1/2}) .
 \end{aligned}                                                     \tag{1}
$$
Here $b_{X,s}$ is the unit covariance response of Paths
at this step. Include the corresponding endpoint bounds
at the adjacent indices. The same choices of $w_s^{\rm pole}$
work at all steps. This test does not change the finite
wave conditions of Step (2), (5).

On the free band at level $s$ write $\delta K_s$ for
the linear response in the normalized centered gluino
two-point function, charge matrix removed, to an
exponent increment of positive degree at identity.
Use the filled-plus bra of Pole. The empty coefficient
of the free band is nonzero since all four spin axes
are antiperiodic and the only zero of its compression
is at zero momentum. This computation is linear even
for an increment of large norm. Equivalently the
increment is multiplied by a variable of square zero.
For the diagonal Fourier entry use unit plane waves
in counting norm. At
$$
              p=\frac{\pi}{n_s}(1,1,1,1)
$$
define the real test of an increment $W$ by
$$
 \mathcal P_s(W)=
     \frac1{24}\Re\operatorname{Tr}
       \left[\frac{\mathrm i\slashed p}{2}
           \big(\delta K_s(p,p)-\delta K_s(-p,-p)\big)\right],
        \qquad w_s^{\rm pole}=\mathcal P_s(W_s).                   \tag{2}
$$
The trace has twelve spin and color entries. Thus the
average over the two momenta reads one on
$-2\mathrm i\slashed p/|p|^2$. The relative wave in
the substitution is $e^z$ on two external sources.

For $W$ a sum of even site words we need only the
following cost. Sum the absolute coefficients of the
words, each weighted by $h_s^m(1+d)^2$ for its number
$m$ of slots and maximum slot distance $d$ from its
assigned root. Divide by $n_s^4$. Denote this value
bound by $\|W\|_{\rm av}$. It is bounded by the
anchored norm of Components at identity, including
for entries represented on different support lists.
The sum can be taken before band projection. Then
$$
         |\mathcal P_s(W)|\le C'_j\|W\|_{\rm av}.                  \tag{3}
$$

To prove this use the normalized pairing rule of
Pole §3. In the quotient the pair connecting the
two source slots to each other cancels. Each
remaining term connects them to two distinct slots
of one word, with the internal ordering sign and
the Pfaffian on its other slots. Here the Pfaffian
is the signed Wick sum of all the internal pairs.
The particle and hole excitation letters anticommute
with one another including across types, by the two
orthogonal projections of Rectangular (7). Thus their
contraction matrix is skew. Its translation symbol
is bounded by $C_j(1+|k|^{-1})$, where $k$ is the
centered fermion momentum. This follows by moving
the $X^\dagger$ letters to the left as in Pole and
using Spin history for $K_0$, the flat centered
propagator. Every entry is a Hilbert space pairing
of two vectors of norm at most $C_j$. In fact use
the polar decomposition of the symbol at each $k$,
putting one positive square root on either side,
then include the endpoint phases and the normalized
counting measure on the mesh. For the skew kernel
one of the two endpoint indices already incorporates
momentum reversal. The mean of $1+|k|^{-1}$ is
bounded by the shell estimate of Pole §3. The Gram
determinant inequality and the square of the
Pfaffian bound the internal factor by $C_j^{m}$.
This avoids a factorial in $m$.

After removal of the normalization $n_s^{-2}$ and
the site phase, each external contraction is a
regular matrix plus one $K_0(\pm p)$ with regular
ends. These ends have bounded first derivatives
by Spin history. For the two external phases use
a shortest lift of the difference of the sites
with its spin sign. The sign is identical at
$p,-p$, while the derivative of the remaining
phase costs at most $C(1+d)$. For the term with
two poles, both change sign under $p\mapsto-p$,
since $K_0$ is odd by Spin history (1). Hence
the difference in (2) gains a factor $C_j(1+d)|p|$
on that term, leaving at most one pole. The same
bound with one pole follows directly for the other
terms. The exterior $\slashed p$ removes this loss.
The cost per word is therefore at most
$C_j^{m+2} m^2(1+d)/n_s^4$. Choose the weights
after the ratios as in Step §1 to absorb this
geometric factor, also at the two neighboring
orders. This proves (3) and the bound on
$w_s^{\rm pole}$ by Regular (1). At an arbitrary
allowed nonzero momentum the same proof without
the difference bounds the diagonal entry by
$C'_j(1+|p|^{-2})\|W\|_{\rm av}$.


## 2. The flat part of the recursion

Let $\mathcal T_s$ be the zero-wave flat
rectangular map divided by its line, retaining
all internal contractions. Use $Q_s^{\rm occ}$
of Loop (2) at zero mass on the cover,
$\mathcal D$ of Step (7), and the superscript
$\mathrm{per}$ for periodization with the actual
spin signs. We claim at identity
$$
 W_s=[\mathcal T_s W_{s+1}]_{>0}
       +\frac{(Q_s^{\rm occ})^{\mathrm{per}}}{\beta_{s+1}}
       +z_s\mathcal D+R_s ,
 \qquad
 \|R_s\|_{\rm av}\le
       C'_j(1+b_{s+1})^{C'_j}\frac{\|E_{s+1}\|}{S_{s+1}}
             +p_s g^3 .                                           \tag{4}
$$
The projection $[\,]_{>0}$ omits the scalar. An
identity after evaluation on the free bands suffices,
using the displayed cost on a representative of the
error. No regularity of an arbitrary incoming
coefficient in ordinary unit link directions is
presupposed.

First use the actual linear wave term of Step (7).
Its error costs $p_s g|z_s|\le p_s g^3$ by Regular.
The short kinetic copies cancel exactly at these
links. Gauge subtractions have no positive degree.
For zero old correction and zero wave use the
two occupied cumulants following Step (6).
At flat output the only positive terms are those of
Loop (2), since the first derivative of the scalar
and the mean of the contracted cubic gradient are
zero by color. This includes the four-slot term.
The second derivative in the two-slot term uses
the actual stationary graph and the actual column.
At this order the slice change is immaterial by
Loop §2, which needs only a root-fixing gauge and
the zero first scalar derivative. Step §2 gives
$p_s g^3$ on the nonretained orders, the profiles,
the winding errors in the kernels and the cut changes.
It uses the actual Spin history bands at the two
ends. An exceptional input has the forced bound of
Step §2. A regular input in a nonsingleton term
costs $p_s g\|E_{s+1}\|\le p_s g^3$ by that same
estimate. The scalar alone cannot produce any
positive degree as a singleton.

For the principal singleton of the regular input
use its exact formula Inherited (2). All the fine
arguments in the tree gauge at coarse identity
have flat center, and $a=gZ$ there. The normalized
Gaussian on the read variables has covariance
$x_{s+1} C[I,I]/\beta_{s+1}$, with the window
covariance $C$ and read list $I$ of Components §2.
Only values at identity are being compared.
Replace $E_{s+1}$ by its flat value on this list.
To check the bound, first discard input covers and
attached kernel lengths exceeding $(1+b_{s+1})^2$
with the spare exponent of Inherited (3) and
Integration §§3–4. The same operation can be
made on the full flat singleton. Its matrices
have those exponential bounds too. The tails,
including the costs of input roots and outgoing
moments, are below $g^3$ by Regular (2).

On a remaining list the absolute first moment of
the largest coordinate of $Z$ is bounded by
a fixed power of $1+b_{s+1}$. The corresponding
number of sites and the anchor displacement
have this same kind of bound by the cover rule
of Step §2. On
$$
       \max_I |Z|\le
          c'_j S_{s+1}/(1+b_{s+1})^{C'_j}
$$
the segment from zero to $gZ$ in tree coordinates
lies in the regular domain. Indeed its link
and plaquette tests hold with a strict margin
by the bounded chart derivatives, starting at
identity, and the interior radii of Components
§§2–3. Choose the displayed power also for all
finite path and guard lengths of this list.
The normalized displacement in an input
direction costs at most
$C'_j(1+b_{s+1})^{C'_j}\max_I|Z|/S_{s+1}$,
since $g/t_{s+1}=1/S_{s+1}$. Apply the first
input derivative to the whole direction.
For the complement use the value bound with the
profiles still present and the Gaussian tail
of Regular (2). This gives the first error in
(4). A change of a slot kernel has the smaller
factor $g$ with the same polynomial costs by
Inherited §2 and Integration §4. The flat
integrand after these changes is independent
of the fine draws. The removal of its interior
profiles costs the same Gaussian tail.

These estimates sum in the indicated value norm.
In detail the change of a factor in the product
of kernels can lose its small end constant once,
at a fixed-ratio cost. Keep the geometric gains
on all remaining slots from Inherited (3), with the
two send weights on each contraction as in Step §2.
They absorb the choices of one changed factor and
the fixed powers of degree. This estimate uses
the original pairing rule before taking absolute
sums over paired slots. The number of input anchors
per output anchor costs $L^4$ and is allowed here.
One can decrease $h_{s+1}$ to $h_s$ on output.
The translations and signs of Lifts give exactly
the finite rectangular map on restoring the flat
kernels. In particular every good indicator is
one on the displayed flat output. Equal opposite
copies used in short alignment have the same
value there, regardless of support. This proves
(4) with the original recursion.


## 3. One step of the test

In order of occurrence in (4) the first three
tests, before their scalar multipliers, obey
$$
 \begin{aligned}
 \left|\mathcal P_s([\mathcal T_s W_{s+1}]_{>0})
                     -w_{s+1}^{\rm pole}\right|
          &\le C'_j n_s^{-1}\|W_{s+1}\|_{\rm av},\\
 \left|\mathcal P_s((Q_s^{\rm occ})^{\mathrm{per}})
                    -2 b_{X,s}\right|&\le C'_j n_s^{-1},\\
              |\mathcal P_s(\mathcal D)-1|&\le C'_j n_s^{-1}.
 \end{aligned}                                                     \tag{5}
$$

For the first identity up to its error,
differentiate the finite quotient after
source substitution in Rectangular (2) and
Elimination (5). A scalar multiple of the
ket drops out. Thus the response is precisely
$S\,\delta K_{s+1} S^T$. The incoming flat
positive exponent summed at identity commutes
with signed translations in the sense of Lifts,
so only equal input momenta survive. In the
principal alias the scalar factor on the two
ends is $L^{-1}h_L(p/L)^{2(j-1)}$ with the
centered box multiplier of Spin history.
The frequency $p/L$ is **exactly** the fine test
of (2). The factor $L^{-1}$ converts $\slashed p$
to $\slashed p/L$, and the even multiplier
differs from one by at most $C'_j|p|^2$.
All other aliases stay at distance at least
$c/L$ from zero. Apply (3) and the last bound
of §1 to get the stated error. For the last
line of (5), the projected derivative of the
flat wave on the normalized pair is $K_0$
by the factor $e^z$ in Elimination (5). Use
the free slope of Pole (3).

For the middle line first take the period
limit and then the soft limit. The normalized
two-source reading of the covariance coefficient
is exactly the contraction of the quadratic
variation of $S K S^T$. Indeed the first
variation of the fine empty coefficient is
zero by color. Its second variation cancels
in the quotient. The other way of computing
this coefficient takes the positive logarithm
at the outgoing wedge, giving Loop (2), since
the mean of each linear term vanishes. These
two finite Taylor calculations agree before
the limits. The cut and period errors on the
local coefficient are exponentially small
in the side by the connected bounds following
Step (6) and Stationary history. The scalar
test in the limit is $2b_{X,s}$ by Paths §1.
To see that the direction in (2) works as
well as the time axis, amputate the two
poles as in Pole §3. The remaining first
derivative enters the trace linearly paired
with the Clifford vector of the momentum
direction, by cyclicity and the free slope.
Its quadratic form in that unit direction
is invariant under pair flips and even
permutations. They kill off-diagonal entries
and equalize the four diagonal ones. This is
a statement on the full conditional coefficient
after returning to the physical slice.

Here is the uniform rate for this last limit.
For either two or four slots the contractions
in (2) have two exterior factors, each a
regular matrix plus one free pole with regular
ends. In the four-slot term the remaining
pair has momenta $k,-k$. It is independent
of $p$ when written in position space.
At an internal displacement $d$ the error
in replacing its mesh sum by the integral
is bounded by $C'_j(1+|d|)/n_s$.
Indeed partition the zone into cells of
width $2\pi/n_s$ about the mesh points.
The cells at distance at most $8\pi/n_s$
from zero contribute at most $C'_j n_s^{-3}$
by the inverse first power bound and the
antiperiodic displacement. On all others
the difference is bounded by the cell
width times $C'_j(1+|d|)(1+|k|^{-2})$,
whose normalized sum is bounded after the
width is removed. The same holds with a
fixed additional number of moments on the
positions by exponential summability of
Loop (2). Apply the odd difference argument
of (3) before estimating this error. Thus
there is no loss of an exterior pole on
changing the internal pair.

For the remaining soft limit use Taylor
to first order with the bounded second
derivatives of the regular factors. On a ray
$p=\tau v$ with $|v|=1$ the free matrix
$\tau K_0(\tau v)$ is regular through zero
with two bounded derivatives by Spin history
§3, factoring the double zero in its scalar
denominator. After the trace and the
factor $\tau$ of (2), a term with two poles
therefore uses a centered first difference
of a regular factor, with error $C'_j|\tau|$
times a fixed position polynomial. For one
or zero poles the same bound follows by
a first derivative or the explicit $\tau$.
The full periodized local kernels can be
summed on their cover with the actual
endpoint phases. All position polynomials
used here fit in their exponential sums.
This proves the middle line of (5).

Finally apply (3) to the error in (4).
By Regular (1)–(2), increasing the finite
delay lists, the total error in (4) after
the test and the replacements (5) is at most
$$
  C'_j(1+b_{s+1})^{C'_j}\,g^2 S_{s+1}^{-31/32}
        +p_s g^3 + C'_j n_s^{-1}
       \le \frac{2}{x_s S_s^{1/2}} .
$$
For example take the first prefactor below
$S_s^{1/16}$ and use $S_{s+1}\ge S_s$.
Consequently $w_s^{\rm pole}$ is the sum
of $w_{s+1}^{\rm pole},2b_{X,s}/\beta_{s+1}$
and $z_s$ up to that error. Rearrangement
gives (1). This derivation uses the
complete positive exponent only in a
linear response on the free band. It
does not evaluate an inverse at an
occupied zero mode of the gauge field.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
