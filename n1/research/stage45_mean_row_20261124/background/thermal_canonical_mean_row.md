# An exact thermal counterexample to canonical mean-row contraction

**24 November 2026. Human operator:** Li Botao. **AI author:** ChatGPT
GPT-6 Astra Pro, background-locality agent. **Task:**
stage45-mean-row-20261124, [Issue 83](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/83).
**Route/interface:** Wilson–Majorana, C15.
**Input:** dc83e119eb1fd5ed4f85ca69f6e56087546cc824.
The independent reference input is
[PR73 at 666f5a0dbfa2b79e97d8958f76fa791bce7504b5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/73).
The frozen earlier interface packet is unchanged.

## 1. Precise assertion and the norm being tested

Use the original Wilson operator, full coisometric average and physical
conditional mean:
\[
 \begin{split}
 D_W(m)&=m+4-\frac12\sum_{\mu=0}^3
       [(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger],\\
 L&=D_W(m)+Q^\dagger Q,\qquad G=L^{-1},\qquad
                       \sqrt3\,GQ^\dagger .
 \end{split}
 \tag{1}
\]
These are the normalizations in
[exact_blocking.md](../../stage30_20261124/wilson/exact_blocking.md),
equations (1)–(6). The coefficient of every one of the 81 fine sites
in one coarse average is \(1/9\). No factor in (1) is rescaled.

The complete canonical exterior coefficient norm of
[majorana_forest_before_compact_integration.md](../../stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md),
section 1, is supremized over the forest variables and fixed root
gauge frames. Its linear-row requirement sums the absolute coefficients
over every retained site, spinor index and adjoint color in those fixed
coordinates. The stronger complete Taylor/support norm includes its
constant coefficient at every real base. Therefore a pointwise
canonical row lower bound already obstructs a uniform upper bound
below one in that complete norm.

Here is an exact counterexample on the original fine torus with
twelve sites in each of four directions. Time is antiperiodic for
the Majorana field; spatial directions are periodic. The coarse
torus has four sites in each direction:
\[
 V_f=12^4=20736,\qquad V_c=4^4=256,\qquad V_f=81V_c.
 \tag{2}
\]
At \(m=0\), on the explicit flat compact field below, one actual
canonical row obeys
\[
 \boxed{\displaystyle
       \|\sqrt3\,GQ^\dagger\|_{\rm canonical\ row}
                         >\frac{7\sqrt3}{12}>1,\qquad
                  \left(\frac{7\sqrt3}{12}\right)^2=\frac{49}{48}.}
 \tag{3}
\]
All four spinor coordinates, all three colors, all 81 sites of each
cell, all 256 coarse sites and the temporal seam remain. The exact
certificate checks every one of the \(12V_f=248832\) complex
fine coordinate equations.

This disproves the proposed uniform canonical-row sufficient condition
(20) of
[exact_next_input_bounds.md](../../stage45_interface_20261124/background/exact_next_input_bounds.md).
It is not a no-go theorem for C15. A gauge-invariant internal norm,
different radius allocation or a more structured contraction may still
work, with its actual comparison to the complete source coefficient
norm proved separately.

## 2. Original spinor convention and a frame-preserving flat field

The calculation uses exactly the pinned matrices in both
[verify_source_probe.py](../../stage35_20261124/sources/verify_source_probe.py),
its function clifford, and
[verify_axial_mass.py](../../stage30_20261124/wilson/axial_mass/verify_axial_mass.py).
In those existing conventions
\[
 \gamma_0=\operatorname{diag}(1,1,-1,-1),\qquad
 \gamma_i=\begin{pmatrix}0&i\sigma_i\\-i\sigma_i&0\end{pmatrix},
 \qquad
 C=\begin{pmatrix}0&\epsilon\\\epsilon&0\end{pmatrix},
 \quad \epsilon=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
 \tag{4}
\]
The exact checker verifies the complete Clifford relations,
Hermiticity, \(C^T=-C\), \(C^2=-1\), and
\(\gamma_\mu^TC=-C\gamma_\mu\). A simultaneous permutation of
site/color/spin coordinate ordering does not change a canonical
absolute row sum. A general unitary change of spinor basis does,
and is not used.

Keep the actual cells \(3X+\{0,1,2\}^4\), rooted at \(3X\).
In the single observation cell \(X=0\), take the gauge frame
\[
                    g=\frac{i(\sigma_1+\sigma_2+\sigma_3)}{\sqrt3};
 \tag{5}
\]
in every other cell take the identity. Use this same frame at
**every fine site of its cell** and define the fine link by the
product of its initial frame and the inverse final frame. Thus
each elementary fundamental plaquette is exactly the identity,
and every global gauge holonomy is trivial. The temporal spin
sign remains the original antiperiodic one.

The adjoint matrix of (5) is
\[
 R=\frac13
 \begin{pmatrix}
 -1&2&2\\
 2&-1&2\\
 2&2&-1
 \end{pmatrix},\qquad
 R^T=R,\quad R^TR=1,\quad \det R=1,\quad
                     \sum_j|R_{ij}|=\frac53.
 \tag{6}
\]
Every internal cell link is still the identity. In particular every
increasing-coordinate averaging-tree link is unchanged; no averaging
path crosses the thermal seam. In the original physical coordinates
\[
                    Q^\dagger Q(x,y)=\frac1{81}\mathbf1
 \tag{7}
\]
when \(x,y\) belong to the same cell, and it is zero otherwise.
This is a statement about the original full matrix, not a restriction
of its domain.

Let the subscript zero mean the identity-link operator with the same
thermal seam. Gauge covariance of the full operators gives the mean
block from coarse cell \(Y\) to a fine site \(x\) in the observation
cell as
\[
 [\sqrt3\,GQ^\dagger](x,Y)
       =R\, [\sqrt3\,G_0Q_0^\dagger](x,Y)\,R_Y^T,
 \quad R_Y=R\ (Y=0),\quad R_Y=1\ (Y\ne0).
 \tag{8}
\]
The free kernel is the identity on the entire color space. Its
same-cell color factor in (8) is therefore one; every other
cell has color factor \(R\). If a fixed spin row has total
absolute sum \(T\) and same-cell contribution \(C_{\rm cell}\),
its physical color row after (8) is exactly
\[
                    C_{\rm cell}+\frac53(T-C_{\rm cell})
                           =\frac{5T-2C_{\rm cell}}3.
 \tag{9}
\]
The proof below does not rely on numerically computed values of
either quantity.

The fixed-root-frame supremum in the accepted norm includes this
configuration. A norm minimizing over independent root frames
would be a different norm. In particular, this example cannot be
removed by the component's already performed internal-tree
trivialization: all those tree links were the identity from the
start.

## 3. The full retained test vector and rational candidate

An absolute matrix row is the supremum of that row acting on a
complex numerical test vector whose individual coordinates have
modulus at most one. Such a test vector evaluates a coefficient
matrix; it does not replace Grassmann fields by commuting fields
in the physical functional.

The file
[thermal_row_rational_candidate.json](thermal_row_rational_candidate.json)
contains the exact rational retained spinor test vector. Its real
and imaginary numerators are integers and its common denominator
is \(65537\). Every one of its \(4V_c=1024\) complex spinor
coordinates is nonzero and satisfies the exact integer inequality
\[
       (\text{real numerator})^2+(\text{imaginary numerator})^2
                                                    \le65537^2.
 \tag{10}
\]
For all three physical colors take that spinor vector with color
multipliers \((1,1,1)\) in \(Y=0\), and \((-1,1,1)\) in every
other cell. Denote this full retained numerical vector by
\(\chi_{\rm test}\). Hence all its \(12V_c=3072\) coordinates are
nonzero and have modulus at most one.

Undoing the cell gauge frame leaves the three color right-hand
sides \((\text{minus},\text{plus},\text{plus})\). Here plus is the
stored spinor test at every cell; minus is that same spinor at
\(Y=0\) and its negative elsewhere. This follows because
\(R(1,1,1)^T=(1,1,1)^T\). The duplicate plus columns are an exact
color identity for this particular test; all three color
equations are reconstructed and checked.

The same data file stores two complete rational fine-spinor
candidates, plus and minus, for these two right-hand sides.
Their denominator is
\[
                     16\cdot65537=1048592.
 \tag{11}
\]
Each contains all \(4V_f=82944\) complex fine-spinor coordinates.
The full physical three-color candidate is formed by putting
minus, plus and plus in the three colors and applying \(R\)
throughout the observation cell. In units of the denominator
in (11), its selected-color numerator inside that cell is
minus the minus numerator plus four times the plus numerator,
divided by three. Its other two color numerators are twice the
minus numerator plus the plus numerator, divided by three.
Outside that cell they are simply minus, plus and plus.
Thus the reconstructed physical candidate, denoted
\(\widetilde u\), has common denominator
\[
                              3145776.
 \tag{12}
\]
The selected original fine site is \((2,0,2,0)\), in the cell
rooted at zero. The selected spin coordinate is the third in
the pinned ordering, and the selected color is the first.
These choices are recorded explicitly in the data file.

For transparency, the candidate generator uses all 81 aliases
and all four-by-four spin matrices. Its centered offset
\((1,-1,1,-1)\) is converted to the original offset
\((2,0,2,0)\) by adding one in each coordinate before writing
the fine array. None of these Fourier choices is trusted by
the exact proof: the independent checker reads only the
rational arrays and acts directly on the original physical
cells, links and seam.

The data encoding is an explicitly documented sequence of
signed integers, compressed without loss. Its decoded bytes
and its complete file have recorded SHA256 digests. No code is
executed from the candidate data.

## 4. Exact full-system residual and the gap

Let
\[
                         r=L\widetilde u-Q^\dagger\chi_{\rm test}.
 \tag{13}
\]
The checker reconstructs this entire physical vector. It does
not merely test a row of a sampled Fourier transform.

With (12), a common denominator for every component of (13) is
\[
                         162\cdot3145776=509615712.
 \tag{14}
\]
The integer row coefficients are exactly as follows.
The Wilson diagonal has multiplier \(4\cdot162=648\);
each of the eight oriented hopping contributions has
multiplier \(162/2=81\); the complete cell sum in
\(Q^\dagger Q\) has multiplier \(162/81=2\).
The right-hand side \(Q^\dagger\chi_{\rm test}\) has
multiplier \(509615712/(9\cdot65537)=864\).
The two temporal boundary directions carry their actual
minus sign separately from the adjoint gauge transport.

At a crossing of the rotated cell, the checker multiplies
by the full integer matrix \(3R\), then divides exactly by
three. The required divisibility is checked in every such
operation. Both transport directions use \(R=R^T\).
The spin multiplication uses the pinned unit-phase
permutation entries of the full matrices (4).

The exact output is
\[
 \begin{split}
 \sum_{\text{all real and imaginary residual entries}}
                  (\text{integer numerator})^2
       &=195450037992,\\
 \max|\text{integer residual numerator}|&=2206,\\
                 \sqrt{195450037992}&\le442098.
 \end{split}
 \tag{15}
\]
The checker verifies the final inequality by squaring integers.
Consequently
\[
 \boxed{\displaystyle
       \|r\|_2\le\frac{442098}{509615712}
                          =\frac{2729}{3145776}.}
 \tag{16}
\]
Every color and spin coordinate contributes to this norm.

For completeness the required inverse estimate is the **flat
first-step** bound of
[PR73, wilson_cell_gap.md, sections 2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/closure/wilson_cell_gap.md).
It is stronger than that packet's unrestricted \(1/108\) gap.
The full one-dimensional internal three-site Wilson form has
eigenvalues \(0,1/2,3/2\), with eigenvectors proportional to
\((1,1,1)\), \((1,0,-1)\), and \((1,-2,1)\).
Taking the complete fourfold tensor list and the original full
average gives, with all 81 modes retained,
\[
 \operatorname{Re}\langle\psi,L_0\psi\rangle
       \ge\frac12\|\psi\|_2^2+\frac12\|Q_0\psi\|_2^2
       \ge\frac12\|\psi\|_2^2.
 \tag{17}
\]
The cross-cell Wilson edge squares are nonnegative, including
the temporal seam. They are kept in the actual matrix tested
in (13). The checker independently verifies all three
one-dimensional eigenvector equations, their orthogonality,
and all 81 lifted cell eigenvalues used in this bound.
Gauge covariance by (5) is unitary on the whole space.
Thus the actual full physical \(L\) has
\[
                               \|L^{-1}\|_2\le2.
 \tag{18}
\]
No physical massless inverse is taken in this argument.

If \(u=GQ^\dagger\chi_{\rm test}\) is the exact full solution,
(13), (16) and (18) give
\[
 \|u-\widetilde u\|_2
        \le2\|r\|_2\le\frac{2729}{1572888}.
 \tag{19}
\]
At the selected physical coordinate the real part of the
candidate is exactly \(1904363/3145776\). Therefore
\[
 \boxed{\displaystyle
 \operatorname{Re}u_{\rm selected}
 \ge\frac{1904363}{3145776}-\frac{5458}{3145776}
 =\frac{1898905}{3145776}
 =\frac7{12}+\frac{63869}{3145776}>\frac7{12}.}
 \tag{20}
\]
Multiplying by the original physical factor \(\sqrt3\), and
using \(\|\chi_{\rm test}\|_{\rm canonical,\infty}\le1\),
proves (3).

## 5. An explicit nearby signed-mass and link domain

The obstruction is stable under a small actual operator perturbation.
Let the changed first-step matrix and average have Hilbert
operator differences bounded by \(\delta_L\) and \(\delta_Q\):
\[
 \|L'-L\|_2\le\delta_L<1/2,\qquad
                      \|Q'^\dagger-Q^\dagger\|_2\le\delta_Q.
 \tag{21}
\]
The full resolvent identity and (18) give
\[
 \|G'\|_2\le\frac2{1-2\delta_L},
\]
\[
 \sqrt3\,\|(G'Q'^\dagger-GQ^\dagger)\chi_{\rm test}\|_2
 \le\frac{192(\delta_Q+2\delta_L)}{1-2\delta_L}.
 \tag{22}
\]
Here the exact count
\(\|\chi_{\rm test}\|_2\le\sqrt{3072}=32\sqrt3\)
and \(QQ^\dagger=1\) have been used. There is no unrecorded
spin/color factor.

For a direct link-domain version, use exactly the source
fundamental-link convention
\[
 U_e(z)=U_e(0)\exp\!\left[\frac i2
                   \sum_{k=1}^3 z_{e,k}\sigma_k\right],
                    \qquad |z_{e,k}|\le\tau,
\]
around the flat field (5), and allow a real first-step mass
\(m\). Continue inverse transports as inverse words.
An adjoint link has operator majorant \(e^{3\tau}\);
an averaging path has at most eight edges; a
\(Q^\dagger Q\) word has at most sixteen. Thus the block
row/column Schur bounds give
\[
 \begin{split}
 \delta_L&\le |m|+8(e^{3\tau}-1)+(e^{48\tau}-1),\\
 \delta_Q&\le e^{24\tau}-1.
 \end{split}
 \tag{23}
\]
For the second line, the rectangular row sum is at most
\((e^{24\tau}-1)/9\), the column sum is at most
\(9(e^{24\tau}-1)\), and their geometric mean gives the
displayed operator bound. All 81 averaging terms remain.
For \(0\le\tau\le1/96\), the elementary series inequality
\(e^t-1\le2t\) for \(0\le t\le1/2\) gives
\[
                  \delta_L\le |m|+144\tau,\qquad
                  \delta_Q\le48\tau.
 \tag{24}
\]
In particular, the completely explicit domain
\[
                       |m|\le2^{-19},\qquad \tau\le2^{-26}
 \tag{25}
\]
has
\[
 \delta_L\le\frac{17}{4194304}<\frac14,\qquad
 \delta_Q+2\delta_L\le\frac{37}{4194304}.
 \tag{26}
\]
The change in (22) is consequently at most
\[
             384\frac{37}{4194304}
                       =\frac{111}{32768}<\frac1{200}.
 \tag{27}
\]
The exact inequality
\[
 \frac{7\sqrt3}{12}>\frac{101}{100}
 \quad\text{follows from}\quad
                 490000>489648.
 \tag{28}
\]
Therefore the same retained test vector proves the stronger-than-one
nearby statement
\[
             \boxed{\|\sqrt3\,G'Q'^\dagger\|_{\rm canonical\ row}
                                                   >\frac{201}{200}.}
 \tag{29}
\]
For real GOOD fields of physical radius \(r\), take additionally
\(\tau\le r/2\); then each three-coordinate real increment has
Euclidean length at most \(r\). If a previously frozen component
uses a smaller signed mass or coefficient domain, take its
intersection with (25). No older component domain is enlarged by
this statement. Internal tree increments may be set identically
to zero, so this nearby failure also has a nonempty intersection
with the actual forest-fixed GOOD coordinates.

The flat field itself has zero curvature and is the flat
stationary configuration for its pure-gauge coarse background.
Consequently the failure already occurs in the constant coefficient
of the actual GOOD reference. No extension of a putative canonical
bound below one to a GOOD neighborhood can repair it.

## 6. What is and is not being certified

The full exact completion remains
\[
 \begin{aligned}
 &3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C}
 \exp\left[
 -\frac12\chi^TC(3-3QGQ^\dagger)\chi
 +\sqrt3\,\eta^TFGQ^\dagger\chi
 -\frac12\eta^TFGC^{-1}F^T\eta\right].
 \end{aligned}
 \tag{30}
\]
Every original row of \(F\), every original odd source \(\eta\),
all contacts and every saturated coefficient remain. The numerical
vector used for the mean-row test is a vector in the full retained
coefficient space. Checking its 3072 entries is not an enumeration
of the exterior source algebra. A lower bound on this linear
coefficient block suffices to refute the proposed uniform upper
bound; no source coefficient has been deleted.

The gap used in (18) and its signed/complex extensions concern the
lifted conditional reference, not a physical mass gap. The exact
finite counterexample settles a universally quantified proposed
canonical-row inequality because one allowed volume and background
already violate it. It is not evidence for an all-volume upper
bound on any other norm.

A spin/color operator-block row, with the internal Hilbert norm,
is invariant under the unitary color frames in (8). It is a
different quantity from (3). Preliminary free-kernel diagnostics
for that norm motivate a separate investigation but provide no
certified tail bound here. Any proposed replacement of the accepted
canonical exterior norm must retain and pay its full source and
degree comparison; a Hilbert spectral estimate alone does not do
so.

## 7. Reproduction, failed diagnostic and attribution

The proof command is

~~~sh
python3 -I -B n1/research/stage45_mean_row_20261124/background/verify_thermal_row_exact.py
~~~

It reads the saved rational candidate and uses only Python
unbounded integers, exact fractions and integer square roots.
It requires neither NumPy, Fourier sampling nor the candidate
generator. It checks:

- all original Clifford/charge identities and all 81 complete
  cell modes;
- all 3072 retained test coordinates and their modulus bounds;
- all 248832 full complex fine equations, hence 497664 real
  integer residual entries;
- all three colors, all 55296 positive internal links and all
  3456 directed temporal seam hops;
- the exact residual, gap-to-error and selected-coordinate
  inequalities (15)–(20).

It writes
[thermal_row_exact_certificate.json](thermal_row_exact_certificate.json).
The optional
[generate_thermal_row_candidate.py](generate_thermal_row_candidate.py)
uses floating arithmetic only to propose rational data; its
printed numbers are not proof. Regenerating a different rational
candidate is legitimate only after the independent checker accepts
that candidate and its new hashes are recorded.

An earlier exploratory \(9^4\) proposal used a unitarily equivalent
spinor representation and incorrectly suggested a canonical-row
counterexample in that volume. It was rejected before authoring
this theorem. In the original pinned spinor basis that smaller
diagnostic did not exceed one. Operator-block row norms are invariant
under that basis change; canonical coefficient row norms are not.
The certified theorem uses only (4), the original physical
\(12^4\) lattice, and the direct residual calculation above.

Human operator: Li Botao. Candidate construction, exact checker and
proof: ChatGPT GPT-6 Astra Pro, background-locality agent. The
coordinating agent supplied the useful rational adjoint rotation
(6) and audited the row normalization; the operator-extraction
agent independently identified the fixed-root-frame scope.
Independent mathematical review is separately attributed in this
packet's reviews directory. It is AI review, not external human
refereeing or formal proof-assistant certification.

This bounded task rules out one proposed canonical-radius repair.
It does not close C14, C15 or C16, and awards no additional points.
