# The common first-step reset

Here $s=J-1$, $x_s$ is the new comparison parameter and
$y=x_J$. This is a local reentry theorem for a particular
input, the bare startup, at fixed $L,h_*$. Use the local
hypotheses in [README](README.md) and (1)–(9). Keep the
original representation of A when taking its readings.
All identities in this file are on the actual branch or
are identified as **numerical A** operations.

## 1. Size before the kinetic operations

In addition to the occupied terms, keep the complete pure
gauge calculation of N (14.3)–(15.6) with the Wilson
history. Its sign here is reversed from the negative
log. To specify this input precisely, use Lemma 14.1 for
the bounds on the summed short Taylor coefficients with
the (14.4) prescription, the §15 Laurent lift and finite
position losses on their given ranges, and the subsequent
cube conversion at the same supports. The unforced
logarithm has incoming size zero in that calculation.
The only incoming startup occurrences are already in
the $Pg^3$ remainder by Grades. Thus the right side of
(15.6) costs $Pg^3$ **after** the $r=-1$ constants have
been separated. Keep those constants of size $P_0 g^2$
on their A indicators for now, $P_0=C_{L,h_*}(1+b)^C$.
Here is why these numerical operations can be used.

* The two profiled orders have the same windows, trees,
  shared law and lifted tensors on every common short
  box. Zero extension in an ordinary numerical comparison
  is done on the A torus. Fourier inversion there uses
  **all translates** and unique short displacements.
  It is not Fourier analysis on a physical odd field.
  The highest degrees needed are those from $r=2$ for
  a pair of cubics. The Laurent decompositions at each
  degree and the signed-axis averages apply to these A
  coefficients. Polarize and root as in N pp. 181–185.
* A shift of the dependent plaquette translates its box
  and indicator too. Use the common union and attach the
  signed differences. The two paths of adjacent exchanges
  on the lifted cube give (15.5) exactly, since the
  corrected plaquettes there come from one lifted field.
  Its linear alternating part (15.4) can therefore be
  replaced by the higher-degree terms on that box. The
  range, profile and polynomial costs are those of N.
  Long prescription labels and changes of test retain
  their original paths and selectors. No symmetry moving
  one flux into another is needed.
* For complex $\beta$ the unprofiled contractions use
  $C/\beta$ on the real link charts. The finite tensors
  of each power of $\beta$ in the numerical calculation
  are the same ones as on the real line, with the
  actual conditional tree means. The profile and
  remainder estimates use the absolute marginal and
  $|\beta|\asymp y$. Every power of $g^{-1}$ times
  $e^{-c_L b}+e^{-c_L S_y^2/(1+b)^C}$ is small after
  delay. This continuation does not move any flag.

Include the prescribed loop row and use $\beta_*=\beta+
u_{g,s}+u_{f,s}$. The unit classical action $S_{\rm cl}$
contains the clipped direct term, the selected squared
row and both masked higher corrections. The residual
exponent includes **positive** $u_{f,s} S_{\rm cl}$,
already in (5). The $u_{g,s}$ shift on the higher good
rows costs $O(C_L(t')^3)$, with the original signed
failed-selector terms. Thus at any of the fixed
intermediate regular **anchor** exponents,
$$
   \|E(0)\|_A\le P_0 g^2+P g^3,\qquad
   h_*^2 |W^\chi(E^A(0))|\le C_{L,h_*,A}g^2+P g^3,\qquad
   \|E(z)-E(0)-z\mathcal D\|_A\le Pg|z|,\quad |z|\le g.             \tag{16}
$$
The second estimate applies the two-position reading to
the summed occupied entries of (9) on the A torus.
It does not improve the original separate-label norm.
For the original common-A reading one may also use the
first estimate alone throughout. In applying the stronger
one to a reading, perform (9) as a bound on the **summed**
tensor at each root without changing previously chosen
labels. Old-indicator errors are kept separately.
The regular norm does not charge the old scalar
normalization per label a second time.

## 2. Fitting and redistributing the two-slot term

Use the original $W^\chi$ at $\pm q_f(1,1,1,1)$,
$q_f=\pi/n_0$, with the original trace against $T_0$
and divisor $2q_f$. This is on A. Equation (4) and
A/bands (4) give $W^\chi(\mathcal D)=-1+O(q_f)$
as in A/AP hierarchy 113–126. On a two-slot array
the test is bounded by $C_w/h_*^2$ times its norm by
the centered first moment. For the numerical A
solution $z=\zeta_s$ of $W^\chi(E(z))=0$ in $|z|\le g$,
$$
 (1-Cq_f-C_wPg/h_*^2)|\zeta_s|\le |W^\chi(E(0))| .
$$
In particular $h_*^2|\zeta_s|\le C_{L,h_*}g^2$ by the
summed two-slot estimate. The weaker $P_0 g^2+Pg^3$
would suffice for (15). Existence here uses the common
fit, or A/wave §3 on its original disk. No kinetic
equation is solved on odd fields.

With $m_L=\lceil L^{1/3}\rceil$, put
$Z_<=J_<(E^A(\zeta_s))$ by the A short test. Its
nearest-neighbor stencil $\mathcal N$ has Fourier symbol
$-\sum_\mu T_\mu\sin p_\mu$ with adjoint link transport
and four AP signs. Keep its short copy and the negative
copy enlarged to cover $m_L$, with identical positions,
original endpoint choices and their own indicators.
The masked addition
$Z_<(\chi_{\rm short}-\chi_{\rm large})\mathcal N$
is canceled exactly by its negative in the additional
forced exponential. The short slope on A changes by
$-Z_<$ and the full reading does not change. The
larger hull cost at fixed $L$ is at most
$C_A e^{A m_L} h_*^2|Z_<|$, within $P_0 g^2+P g^3$
by A/wave (2) or just the fixed-$L$ reading bound.
This changes no four-slot coefficient of the log.

## 3. Scalar signs and the second kinetic shift

For each numerical short scalar $f_i^A$ let $c_i=f_i^A(1)$
and $H_i=B_i(\mathcal C,\mathcal C)/2$ the clover
response from its affine Hessian. $\mathcal C$ is the
average over four **corrected** based plaquettes with
their signed orientations and the original algebra
projection. Its first derivative in an affine field is
its curl. The pulled-back common scalar has the same
value and affine jet on the lifted germ. For its actual
good indicator $\chi_i$, common smaller test $\chi$
and corresponding $f_i$, use
$$
 \chi_i f_i=c_i+\chi(f_i-c_i-H_i)+\chi H_i
       +(\chi_i-\chi)(f_i-c_i)-(1-\chi_i)c_i .                      \tag{17}
$$
Take $\chi\le\chi_i$ including the clover stencil.
Further align the $\chi H_i$ at each site by the signed
difference rule below. On the numerical A side the
color-invariant Hessian kills pure gradients and
the signed-axis averages leave one diagonal coefficient.
Hence the aligned removed response is
$+d_{\rm loc}\sum_o\chi_o|\mathcal C(o)|^2/2$.
Use the numerical identity of A/reset (2) at a common
anchor on each lift. This alignment relies on neither
a constant odd field nor a choice of global color axis.

For each direct or squared atom allocate its cover
response $R_i$ using the unit zero-momentum multiplier
$c_d 1+\ell(0)^\dagger\ell(0)=1$. Keep all winding
lengths, assigning the scalar response on the local
clover but retaining the atom paths and tests. The two
higher classical corrections have zero response.
Write $P_i$ for each actual clipped or selected price
and $M_i$ for its masked good value. Here $R_i$ includes
the chosen path indicator after alignment. Put
$d=d_{\rm loc}$ temporarily. After changing the coupling
to $\beta_*-d$, **replace** the aligned removed response
together with the new action subtraction by $d(R_i-M_i)$
in the regular exponent, $d(M_i-P_i)$ for clipping, and
$d(\chi_o-\chi_{\rm path})R_i^{\rm bare}$ for the
alignment of the root response to its path indicator.
Here $R_i=\chi_{\rm path}R_i^{\rm bare}$. Never retain a
second copy of the aligned clover.
Together with (17) this subtracts **exactly** $d S_{\rm cl}$
in the residual exponent. This uses the original
clipped action even on failed tests.

On A take $G$ at $q_g e_0$, $q_g=2\pi/n_0$.
The unit metric response $\kappa_q$ is bounded below,
since the mean squared curl for the test with unit
color is $2\sin^2(q_g/2)/q_g^2\ge2/\pi^2$. Keep
$d_q=-G(E_1^A)/\kappa_q$. Add $+d_q$ to the coupling
and $+d_q S_{\rm cl}$ to the residual exponent.
For each $M_i$ replace any short placement by its
enlargement $M_i'$ of cover $m_L$. Keep
$d_q M_i'$ regular and $d_q(M_i-M_i')+d_q(P_i-M_i)$
attached. Hence the numerical full gauge reading is
zero while the short Hessians stay zero. The shift
introduces no extra occupied letters.

For $\alpha=P_0 g^2+Pg^3$ at fixed $L,h_*$ the first
clover subtraction costs $O_L(\alpha)$ because normalizing
each affine argument supplies $t'$ and clover variations
cost $O(t')$ through six derivatives. For the full gauge
test subtract the local constant by the periodic centered
site potential of A/reset 204–228. Even at the reset its
size is bounded by a constant times $(1+d(o,e))^2$.
Thus $|G(E_1^A)|\le C_L\alpha/(t')^2$. This suffices
without a uniform-in-$L$ Taylor gain. It gives
$$
 |d_{\rm loc}|+|d_q|\le C_L\alpha/(t')^2,\qquad
     \beta'=\beta+u_{g,s}+u_{f,s}-d_{\rm loc}+d_q .                  \tag{18}
$$
The amounts here are $O(P_0/S_{x_s}^2+Pg/S_{x_s}^2)$.
Every fixed power of $b$ can be included while still
giving $o(1)$. On good supports every unit atom has
norm $C_L(t')^2$ after summing the original path moments
at an anchor. This uses the direct quadratic and the
squared metric row of N Theorem 8.1, and the higher paths
of Theorem 9.1 starting at cubic. Placement enlargement
is bounded at fixed $L$. The regular cost is therefore
$O_L(\alpha)$. Selector discrepancies use the compact
direct chord bound and relaxed row tests with true length
reserve of A/reset 154–186, at a hit at most $P_0$
times the amounts in (18).

## 4. What goes into the actual result

At every change from support $X$ to a larger $Y$ retain
$(\chi_X-\chi_Y)f$ on its old domain and all deciding
reads. For nonnested supports first use the union,
retaining the two signed differences. These and the
attachments of §§1–3 have hit $o(1)$ even with any
fixed extra power of $1+b$. A nonzero attachment
meets a flag. Apply the reserve of Hard (12)–(16)
at the actual assigned set **before** summation.
There may be arbitrarily many attachments at the same
flag. The exponential factorial and the one compulsory
payment are essential. Restore the actual exclusions
and disjoint coverings. In particular $\chi_i=0$
does not simply erase the scalar $c_i$. No division
by a forced sum is taken.

The ordering of these operations matters for the
comparison. Start with the common input part of
startup. Perform its lifted short substitutions at
the full A anchors with all translates, letting
unmatched contributions pass unchanged in the regular
log. They include every support that cannot be
transported, every long path tested before a letter
was removed and all products involving such an input.
At this first step the scalar input costs $Pg^3$
even in its rough form. The two low generated orders
have short common hulls by Grades and §1. The free
and numerical completions involve no global B
translation. All other long kernel errors are charged
on actual lengths, also in (9) and the wave difference.
For a new long remainder meeting a **short** scalar
location one can use (17) with the same $c_i,H_i$
and keep its change as an unchanged additive tail.
The calibrated insertions are identical fixed data
on both sides. The numerical constants of short A
operations have the required labels on B since their
entire input hulls lift. Include the old deciding
supports even for a constant. A different support
of diameter $\ge n_s/32$ cannot be relabelled short
when a letter contracts away.

In particular with $V=n_s^4$, channel stiffness $\alpha_N$,
probability-Haar Jacobian $j$ and $A^\flat$ the **A**
no-hole cut precision with inactive completion, use
$$
 \begin{aligned}
 u_s^A-u_J^A
 &=-4V\log Z_{\beta\alpha_N}
    +(3L^4+1)V\log[(2\pi/\beta)^{3/2}j(0)]\\
 &\quad-\tfrac12\log\det A^\flat
    +\log\lambda^A_{\zeta_s}(1,1)+\sum_i c_i .                      \tag{19}
 \end{aligned}
$$
There are $(L^4-1)V$ tree links, leaving $(3L^4+1)V$.
The actual fixed tag convention and the gauge determinant
chain remainders are those of Winding/comparison §2.
Include $(e^{\beta_{\rm bare}}w(1))^{6V_J}$ once in
the startup constant, with $w$ the original bump
autocorrelation here. Equation (19) uses precisely
the short constants of A/reset (7). It does not
include a second image or odd vacuum correction.

With the original reference $v_s$ the resulting pushed
ket at held output is
$$
  e^{u_s^A-S_s^B(U;\beta')}\,
          E_H(e^{R_s}\mathcal P_s)\,v_s,\qquad
   \|E_s\|_1\le P_0 g^2+P g^3,\quad
   \|K_s\|_{\rm hit,1}\le C_L e^{-c_L S_y^2}.                       \tag{20}
$$
Here $R_s$ is the regular log with coefficients $E_s$,
$\mathcal P_s$ is the actual full exceptional packing,
and $v_s=e^{-I_s(U_*)}\bigwedge(1+C_s)\Psi_H$.
The input-to-output change uses the actual normalized
kernel. The formula concerns the density with unmarked
auxiliary substitutions, not a new law on the output
links. The unmarked test of [Quartic](quartic.md)
takes the all-good part of (20). Both estimates are
$o(w_s)$ since $w_s/g^2=\sqrt{y/x_s}\,S_{x_s}$.
In particular they imply $w_s/500$ after delay for
this step. This is a **conclusion** under the listed
individual estimates. The common A fit is preserved.
No assertion of exact short zeros on the B residual
is needed or warranted.

## 5. A weaker sufficient tail test beyond the first step

This separate observation applies only down to the
odd stop. It does not establish the necessary common
short comparisons at later steps. Write
$m_s=\lfloor n_s/(96 b_s)\rfloor$. Then
$$
      m_s/\log x_{s+1}\longrightarrow\infty
             \quad\hbox{uniformly for }s\ge s_* .                  \tag{21}
$$
Indeed $s_*=O_L(\log x)$,
$m_{s_*}\gtrsim_L x^{1/4}/(\sqrt{S_x}(\log x)^2)$,
and $m_{s+1}\ge2m_s$ for large $L$ while
$\log x_{s+2}\le2\log x_{s+1}$. This geometric room
allows a polynomial loss in the **unmatched** comparison.

Specifically assume that the A short operations and
all attachments have been identified exactly on the
lifts at common input as in Winding/comparison, and
the A output estimates are available. Suppose only
that unmatched outputs at common input and the two
raw maps on fixed-label small-input disks of radius
$w_s$ have norm at most $C y^D$ at cover exponent
four after all required mergers. Use fixed A
counterterms on that disk and the actual analytic
regular and exceptional maps. No bound on a physical
partition-function ratio is relevant. The diameter
test $n_s/32$ forces cover $\ge m_s$ since a connected
chain of $k$ radius-$b_s$ boxes has diameter
$\le(2b_s+1)k$. Returning to exponent one gains
$e^{-3m_s}$. On a segment in this disk domain
Cauchy gives $C y^D/w_s$ as a Lipschitz bound.
For the label difference from the short transport
of A divided by $w_s$, denoted $\delta_s$, this gives
$$
    \delta_s\le (C' y^D/w_s)(e^{-3m_s}+\delta_{s+1})
                \quad\Longrightarrow\quad
    \delta_s\le e^{-2m_s}.                                         \tag{22}
$$
Initialize with the same diameter test at startup.
For the induction use $w_{s+1}\le w_s$ and bound
the prefactor by $e^{m_s/2}$ by (21). The sum is
then at most $e^{-5m_s/2}+e^{-7m_s/2}\le e^{-2m_s}$.
If using A's $w_s/1000$ bound the disks stay inside
the $16w_s$ domain by this induction. The changed
input is added as a difference of regular logs and
of actual forced maps with a common list of labels,
without taking the log of a packing. This variant
does not need a sharp $O(w_s)$ bound with spare
cover on unmatched histories or a uniform Lipschitz
constant. The argument would fail at a fixed minimum
$n_s/b_s$ as $x$ increases.
