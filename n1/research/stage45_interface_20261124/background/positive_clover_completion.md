# Exact positive completion of all twenty-one curvature channels

**Human operator:** Li Botao. **AI author:** ChatGPT GPT-6 Astra Pro,
background-locality agent. **Task:** stage45-complete-interface-20261124.
**Route and interface:** Wilson–Majorana, C15. **Input:**
a573a6a4aab8412655530317e6e4fae2dac7e617. **Live coordination:**
[Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74),
the child of [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72#issuecomment-7151659336).
All new work is in the registered stage45_interface_20261124/background
directory. No milestone completion or additional points are asserted.

The result below allows every real sign of every one of the twenty-one
extracted clover-pair coefficients. It gives an exact compact positive
decomposition, an explicit surviving Wilson reserve, complete local
coefficient budgets, and the square-root moment needed for weak energy
allocation. A fixed-real-background extension gives positive centered
cuts with a quantitative smaller curvature domain. The actual generated
coefficient bound, complete stationary/coarse composition, full physical
source control and next-input membership are separate requirements.

## 1. The coefficients that can be absorbed

Use the exact sixty-eight-channel prescription of
[full_output_finite_cutoff_extraction.md](../../stage40_connected_20261124/extraction/full_output_finite_cutoff_extraction.md).
The six planes are ordered as \(01,02,03,12,13,23\). Its actual compact
operators are
\[
 \sum_x\operatorname{Tr}
       [F_p^{\rm clover}(x)F_q^{\rm clover}(x)],\qquad
 F_p^{\rm clover}(x)=\frac18\sum_{\ell=1}^4
                  (U_{p,\ell}(x)-U_{p,\ell}(x)^{-1}),\quad p\le q.
 \tag{1}
\]
The trace is the fundamental two-dimensional trace. Each of the four
leaves is the full positively oriented plaquette based at \(x\).
Complementary-plane coefficients, including the three orientation-odd
combinations, are retained.

Suppose a chosen next reference \(S^+\), at its actual chosen coupling
\(g>0\), has already been subtracted from the full output. In this note
\(c_{pq}\) means the coefficient in that **exact residual logarithm**.
In terms of the linear finite-volume extraction prescription this is
\[
 c_{pq}
 =c_{pq}(\log\rho_{\rm out})
             -c_{pq}(-S^+/g^2).
 \tag{2}
\]
The same prescribed small-volume dependencies are used on both sides.
The classical gauge action must not be counted a second time by adding
the full output coefficient to a reference that already contains it.
Every other extracted term and the whole exact remainder remain.

For the positivity statement first assume \(c_{pq}\in\mathbb R\).
Denote its action coefficient by
\[
                         \lambda_{pq}=g^2c_{pq}.
 \tag{3}
\]
These are derived coefficients, not extra physical parameters. If the
actual coefficients are complex, (3) may instead use their real parts;
the full imaginary parts then stay, with their original signs, in the
interaction. A positivity assertion about arbitrary complex coefficients
would be false. Reality of generated coefficients is not proved here.

The source positive reference has the exact finite-atom decomposition
\[
 S^+=\frac c2 S_W+\text{a sum of nonnegative atoms},
 \qquad
 c=\frac{\alpha}{722},\quad \alpha=(2/\pi)^{12},\quad
 S_W=4\sum_{\rm plaquettes}(1-\operatorname{Tr}U_p/2).
 \tag{4}
\]
This is equation (9) of
[positive_reference_localization.md](../../stage40_connected_20261124/compact/positive_reference_localization.md).
It holds for its finite positive length split and for the full positive
reference. Any removed-from-the-reference tail retains its exact
interaction sign. The theorem below does not replace that tail.

## 2. An exact Wilson reserve for the clover squares

For the following identity only, write the full Hermitian leaf matrix
and its clover mean as
\[
 A_{p,\ell}=\frac{U_{p,\ell}-U_{p,\ell}^{-1}}{2i},
 \qquad
 G_p=-iF_p^{\rm clover}=\frac14\sum_{\ell=1}^4 A_{p,\ell}.
 \tag{5}
\]
This is matrix algebra; no gauge or spinor component is removed. For one
SU(2) plaquette, put \(w=\operatorname{Tr}U/2\in[-1,1]\). Its exact
characteristic identity gives
\[
 \operatorname{Tr}A^2=2(1-w^2),\qquad
 4(1-w)-\operatorname{Tr}A^2=2(1-w)^2.
 \tag{6}
\]
The trace of a square of any Hermitian matrix is nonnegative.
No commutation between different leaf matrices is needed for
\[
 \frac14\sum_{\ell=1}^4\operatorname{Tr}A_{p,\ell}^2
       -\operatorname{Tr}G_p^2
   =\frac1{16}\sum_{\ell<\ell'}
           \operatorname{Tr}(A_{p,\ell}-A_{p,\ell'})^2.
 \tag{7}
\]
Indeed expansion of the right side gives
\(\frac14\sum_\ell\operatorname{Tr}A_\ell^2
 -\frac1{16}\operatorname{Tr}(\sum_\ell A_\ell)^2\).
The pair sum in (7) is unordered; an ordered pair sum would have
coefficient \(1/32\).

After summing \(x\) and the six planes, each positively oriented
plaquette occurs exactly four times as a clover leaf, up to a unitary
change of basepoint. Thus (6) and (7) give the all-compact identity
\[
 \boxed{\begin{aligned}
 S_W-\sum_{x,p}\operatorname{Tr}G_p(x)^2
 ={}&\sum_{\rm plaquettes}2(1-\operatorname{Tr}U_p/2)^2\\
 &+\frac1{16}\sum_{x,p}\sum_{\ell<\ell'}
              \operatorname{Tr}(A_{p,\ell}(x)-A_{p,\ell'}(x))^2
 \ \ge0 .
 \end{aligned}}
 \tag{8}
\]
Every complete loop and its basepoint transport remains in (8).
On a periodic lattice of any positive side lengths, all translations
are bijections and the four labelled leaves are retained with
multiplicity. Wrapping or coinciding leaves therefore does not alter the
identity. The gauge fields are periodic in the source problem; the
fermion temporal sign is unchanged because no fermion factor is changed.
For a different open-boundary prescription, omitted leaves would require
its own boundary reserve. No open-boundary assertion is made here.

## 3. All real signs and the retained compact reserve

Extend \(\lambda_{pq}\) symmetrically to \(p\ne q\), without doubling
the unordered sum. Define the nonnegative reserve expenditure and the
remaining six diagonal weights by
\[
 \begin{split}
 \rho_{\rm clover}
   &=\max\left\{0,\,
          \max_p\left(\frac12\sum_{q\ne p}|\lambda_{pq}|
                                           -\lambda_{pp}\right)\right\},\\
 t_p&=\rho_{\rm clover}+\lambda_{pp}
                              -\frac12\sum_{q\ne p}|\lambda_{pq}|\ge0.
 \end{split}
 \tag{9}
\]
Here \(\rho_{\rm clover}\) is not the analytic coarse-field radius
\(\rho\) of the source. For each unequal pair the exact equality is
\[
 \lambda_{pq}\operatorname{Tr}(G_pG_q)
 =\frac{|\lambda_{pq}|}{2}
        \operatorname{Tr}(G_p+\operatorname{sgn}(\lambda_{pq})G_q)^2
   -\frac{|\lambda_{pq}|}{2}
                \bigl(\operatorname{Tr}G_p^2+\operatorname{Tr}G_q^2\bigr).
 \tag{10}
\]
A zero coefficient contributes the identically zero atom and needs no
sign choice. Combining (4), (8) and (10) gives
\[
 \boxed{\begin{aligned}
 S^+ +\sum_{p\le q}\lambda_{pq}\sum_x\operatorname{Tr}(G_pG_q)
 ={}&\left(\frac c2-\rho_{\rm clover}\right)S_W
          +(S^+-\tfrac c2S_W)\\
 &+\rho_{\rm clover}
                 \left(S_W-\sum_{x,p}\operatorname{Tr}G_p^2\right)\\
 &+\sum_p t_p\sum_x\operatorname{Tr}G_p^2\\
 &+\sum_{p<q}\frac{|\lambda_{pq}|}{2}
       \sum_x\operatorname{Tr}
               (G_p+\operatorname{sgn}(\lambda_{pq})G_q)^2 .
 \end{aligned}}
 \tag{11}
\]
Every term after the first line is represented by the actual positive
finite-support atoms in (8), (10), or the source decomposition. Therefore
\[
 \boxed{\rho_{\rm clover}\le c/4
  \quad\Longrightarrow\quad
 S^+ +\sum_{p\le q}\lambda_{pq}\sum_x\operatorname{Tr}(G_pG_q)
                                      \ge(c/4)S_W .}
 \tag{12}
\]
All twenty-one real signs are allowed. The criterion is a sufficient
row-deficit bound; it is not asserted necessary.

The change of reference is an exact identity of the original density:
\[
 \begin{aligned}
 &\exp\!\left[-S^+/g^2+
       \sum_{p\le q}c_{pq}\sum_x\operatorname{Tr}(F_p^{\rm clover}F_q^{\rm clover})
       +\text{the complete remaining logarithm}\right]\\
 &\quad=\exp\!\left[-\frac1{g^2}
       \left(S^++\sum_{p\le q}\lambda_{pq}
                      \sum_x\operatorname{Tr}(G_pG_q)\right)
       +\text{the same complete remaining logarithm}\right].
 \end{aligned}
 \tag{13}
\]
No measure normalization, Pfaffian, source coefficient, holonomy,
mass parameter or higher interaction is divided out or omitted.

## 4. Complete coefficient and support budgets

Use the source's complete Taylor norm for each fine link
\(U_e=U_{e,0}\exp(iv_e\cdot\sigma/2)\) at component radius \(s>0\),
about any real compact center. A word of length four has coefficient
norm at most \(e^{6s}\); the trace costs at most two. The following
budgets sum all Taylor degrees, including the constant. Each support
contains all its actual loop vertices and positive links.

| Added positive atom | Absolute word/Taylor budget | Maximum sites | Maximum links | Real coordinates |
|---|---:|---:|---:|---:|
| \(2\rho_{\rm clover}(1-\operatorname{Tr}U_p/2)^2\) | \(8\rho_{\rm clover}e^{12s}\) | 4 | 4 | 12 |
| \(\rho_{\rm clover}\operatorname{Tr}(A_\ell-A_{\ell'})^2/16\) | \((\rho_{\rm clover}/2)e^{12s}\) | 7 | 8 | 24 |
| \(t_p\operatorname{Tr}G_p^2\) | \(2t_pe^{12s}\) | 9 | 12 | 36 |
| \(|\lambda_{pq}|\operatorname{Tr}(G_p\pm G_q)^2/2\) | \(4|\lambda_{pq}|e^{12s}\) | 17 | 24 | 72 |

For the first row, \(2(1-w)^2=3-4w+w(U^2)\) has absolute
normalized-trace word coefficient sum eight. The other rows follow
from \(\|A_\ell\|_s,\|G_p\|_s\le e^{6s}\).
All their words have fine length at most eight.

A root belongs to at most \(24=6\cdot4\) translated plaquette
supports, \(252=6\cdot6\cdot7\) translated two-leaf supports,
nine translated supports for one specified diagonal plane, and
seventeen translated supports for one specified unequal pair.
The actual finite rooted coefficient norm at support weight
\(e^{a|Y|}\) is consequently bounded by
\[
 \boxed{\begin{aligned}
 e^{12s}\bigg[
 &192\rho_{\rm clover}e^{4a}
 +126\rho_{\rm clover}e^{7a}\\
 &+18e^{9a}\sum_p t_p
 +68e^{17a}\sum_{p<q}|\lambda_{pq}|
 \bigg].
 \end{aligned}}
 \tag{14}
\]
The complete word budget with zero support weight and zero radius is
\[
 {\cal P}_{\rm clover}
       =318\rho_{\rm clover}
           +18\sum_p t_p+68\sum_{p<q}|\lambda_{pq}|.
 \tag{15}
\]
In particular (14) is at most
\[
 e^{12s+17a}
       \left[426\rho_{\rm clover}
                  +68\sum_{p\le q}|\lambda_{pq}|\right],
 \tag{16}
\]
because \(\sum_p t_p\le6\rho_{\rm clover}+\sum_p|\lambda_{pp}|\).
Periodic identifications reduce distinct support sizes; all labelled
atoms and their original multiplicities still contribute to the sums.

For the weak-energy theorem, its \(D_i\) is the number of real integrated
coordinates on an atom footprint, and \(M_i\) is its complete coefficient
budget at \(s_0\). The moment actually required there is
\(\sup_x\sum_{i:x\in Y_i}e^{2a|Y_i|}\sqrt{M_i}(D_i+1)\).
The new physical positive atoms have the explicit bound
\[
 \boxed{\begin{aligned}
 {\cal M}_{\rm clover}\le e^{6s_0}\bigg[
 &312\sqrt{8\rho_{\rm clover}}\,e^{8a}
 +6300\sqrt{\rho_{\rm clover}/2}\,e^{14a}\\
 &+333\sqrt2\,e^{18a}\sum_p\sqrt{t_p}
 +2482e^{34a}\sum_{p<q}\sqrt{|\lambda_{pq}|}
 \bigg].
 \end{aligned}}
 \tag{17}
\]
The constants are respectively \(24\cdot13\), \(252\cdot25\),
\(9\cdot37\), and \(2\cdot17\cdot73\). This is a sum over the
actual positive list. It is not obtained by taking a square root of an
abstract interaction norm.

## 5. Real staircase centering and positive cuts

This section holds at a fixed actual real staircase \(E\), uniformly
over every such staircase with
\(\|E_p-1\|\le\delta\le1\). It does not differentiate \(E\) with
respect to coarse Taylor parameters. Assume the source's original
finite positive-reference and averaged-kernel inputs, with its
explicit finite error constant \(C_{\rm fin}\) in
[all_depth_relative_centering.md](../../stage40_connected_20261124/compact/all_depth_relative_centering.md),
equation (9). Include all added length-eight atoms in the finite
reference.

In every added positive square replace a leaf \(U_{\ell}\) by
\(E_{\ell}^{-1}U_{\ell}\), preserving its based loop, and replace
the individual plaquette in the first row of the table in the same
way. The resulting matrices remain unitary; all squares have zero
value and gradient at \(U=E\). The retained relative Wilson reserve
in (11) is \((c/2-\rho_{\rm clover})S_W^{\rm rel}\).
One must not infer an extra relative clover identity from (8):
different relative leaves need not be conjugate to the same relative
plaquette. Here the identity is applied to the physical field first,
and its already positive atom list is then made relative.

For a normalized trace word with absolute coefficient \(b_i\),
fine length \(\ell_i\le8\), and at most two inserted leaf factors,
the exact telescoping and Taylor remainder of the source give
\[
 \left|\,[\text{physical word}-\text{relative word}]
                 -\text{constant}-\text{linear term}\,\right|
       \le \frac{\delta\ell_i^2b_i}{4}
                                  \sum_{e\ {\rm in\ its\ footprint}}|v_e|^2.
 \tag{18}
\]
The derivation is unchanged for clover leaves: their background
plaquette holonomies are unitary conjugates of elementary background
plaquettes, so each inserted factor is within \(\delta\) of one.
Every derivative is along \(U_e=E_e e^{itv_e\cdot\sigma/2}\);
no derivative of a principal logarithm or indicator occurs.

The new positive list in (14) has added energy-row cost at most
\(16{\cal P}_{\rm clover}\delta\).
To compare with the old full reference subtract the removed
\(\rho_{\rm clover}S_W\) explicitly. Its nonconstant word coefficient
is \(4\rho_{\rm clover}\), length four, with at most twenty-four
translated plaquette anchors through a root. Even using the larger
two-insertion version of (18), its extra energy row is at most
\(384\rho_{\rm clover}\delta\). Thus a sufficient actual finite-list
constant is
\[
 C_{\rm fin,new}
       = C_{\rm fin}+384\rho_{\rm clover}
                                  +16{\cal P}_{\rm clover}.
 \tag{19}
\]
This conservative subtraction bound avoids relying on cancellations
between positive atom lists.

The averaged-filling argument in the source is linear in the retained
Wilson coefficient. Its initial on-site reserve is therefore
\[
 2h_{\rm rel,new}\sum_e\|1-e^{iv_e\cdot\sigma/2}\|^2,\qquad
       h_{\rm rel,new}=\frac{c-2\rho_{\rm clover}}{6816}.
 \tag{20}
\]
For \(|v_e|\le2\pi\),
\(\|1-e^{iv_e\cdot\sigma/2}\|^2
 =4\sin^2(|v_e|/4)\ge |v_e|^2/\pi^2\).
Add the individual bound in (18) to each signed centered error atom,
making it nonnegative, and subtract the same quadratic polynomial
from half of (20). Therefore the explicit nonempty real domain
\[
 \boxed{\rho_{\rm clover}\le c/4,\qquad
 \delta\le\min\{1,h_{\rm rel,new}/(\pi^2 C_{\rm fin,new})\}}
 \tag{21}
\]
retains \(h_{\rm rel,new}\sum_e\|1-e^{iv_e\cdot\sigma/2}\|^2\).
Every original positive cut keeps this local reserve. Its Hessian
lower bound is
\[
 \boxed{h_{\rm new}=\frac{c-2\rho_{\rm clover}}{13632}
                                      \ge \frac c{27264}.}
 \tag{22}
\]
The complete constants and homogeneous linear terms have only been
displayed and relocated, not omitted. Their cancellation may be used
only at the actual stationary point of the full physical scalar action.

There is also a completely explicit fixed-\(E\) moment for these
compensated positive atoms. A new atom with word budget \(b_i\) has
relative coefficient budget \(b_i e^{12s_0}\). Its centered
physical-relative error has budget at most \(2b_i e^{12s_0}\);
deleting its exact constant and linear coefficients only decreases
this coefficient norm. Its compensation has budget at most
\(16b_iD_i s_0^2\) for \(\delta,s_0\le1\).
Since \(D_i\le72\),
\[
 1+\sqrt{2+16D_i}\le1+\sqrt{1154}<35.
 \tag{23}
\]
The new relative and compensated-error atoms together thus cost at
most \(35{\cal M}_{\rm clover}\).
For the removed Wilson term one may use
\((2+4\cdot12)4\rho_{\rm clover}e^{6s_0}
 =200\rho_{\rm clover}e^{6s_0}\).
Here \({\cal M}_{\rm old}\) means the explicit conservative sum of
equations (15) and (16) of
[weak_energy_trace_and_fixed_angle.md](../../stage40_connected_20261124/compact/weak_energy_trace_and_fixed_angle.md),
at its stated \(a,s_0,N\) domain. It does not mean an arbitrary smaller
exact norm of the old atom list. Its core budget has the term \(10002\):
the original filling budget is below 5000, the factor two pays both
parts of the gauge/kernel split, and the final two pays both signs
of the compensating quadratics.

This same conservative core budget also bounds the changed filling
and on-site bracket. In fact the new filling coefficient
\(c/2-\rho_{\rm clover}\) and the complementary kernel coefficient
\(1-c/2+\rho_{\rm clover}\) both lie in \([0,1]\). Their two complete
budgets remain below 10000. The total subtracting quadratic coefficient
row is at most \(C_{\rm fin,new}\delta\le h_{\rm rel,new}/\pi^2\)
by (21). There are at most 324 positively oriented fine links,
hence 972 real coordinates, per coarse cell. At \(s_0\le1\) its
complete coefficient budget per cell is at most
\[
 \frac{972h_{\rm rel,new}s_0^2}{\pi^2}
       \le\frac{972c}{6816\pi^2}<1.
\]
Thus the same final two pays both signs, including the newly enlarged
subtracting quadratic. Its coefficients are fixed real numbers; their
sum can be grouped on the corresponding original on-site links.
The smaller remaining on-site chord term is also covered by the
unchanged conservative filling budget. The source's fixed core box
contains these links. The pair contribution of the old reference is
unchanged. Consequently the entire enlarged fixed-\(E\) list obeys
\[
 \boxed{{\cal M}_{\rm new}\le
 {\cal M}_{\rm old}+35{\cal M}_{\rm clover}
       +312\sqrt{200\rho_{\rm clover}}\,e^{3s_0+8a}.}
 \tag{24}
\]
The last support factor \(e^{8a}\) pays the removed Wilson plaquette
support. Each added positive compensated-error atom retains its whole
original footprint; only the subtracted constant quadratic sum has
been regrouped on its actual on-site links as just justified.

For any established complete cut precision
\(C^{-1}-pV\ge\delta_0I\), \(p>1\), choose the actual weak reserve
from this moment:
\[
 \begin{split}
 \kappa_0&=\frac1{{\cal M}_{\rm new}}
        \min\{\delta_0/(16p),h_{\rm new}/(32\pi^2)\},\\
 \kappa_i&=\frac{\kappa_0\sqrt{M_i}}{D_i+1},\qquad
 W_i=2\kappa_i I_{\rm footprint(i)},\\
 0<r&\le\min\left\{s_0,\,
       \frac{\kappa_0s_0^3}{2{\cal M}_{\rm new}},\,
       \frac{\varepsilon\kappa_0s_0^3}
                            {4e^{1/8}{\cal M}_{\rm new}}\right\}.
 \end{split}
 \tag{25}
\]
If the moment is zero, there are no such weak atoms and no division is
needed. Equations (7)–(12) of
[weak_energy_trace_and_fixed_angle.md](../../stage40_connected_20261124/compact/weak_energy_trace_and_fixed_angle.md)
then give
\[
 p\sum_i W_i\le\delta_0I/8,\qquad
 \sum_i\kappa_iI\le h_{\rm new}I/(32\pi^2),\qquad
 \sup_x\sum_{i:x\in Y_i}e^{2a|Y_i|}b_i
             e^{\operatorname{Tr}W_i/\delta_0}\le\varepsilon.
 \tag{26}
\]
Here the last \(b_i\) is the weak-exponential budget defined in that
source, not the word coefficient used in the proof of (18).
No independence between different weak envelopes is used.

Equations (19), (21), (22), (24) and (25) are an explicit update of the
real positive-reference and weak-energy inputs once the actual
twenty-one coefficients are given. Their constants are independent of
periodic volume; a uniform coefficient bound gives a uniform domain.
They alone do not replace the full coefficient-valued cut theorem.
In particular, after \(E\) is treated as an analytic coarse function
and the actual stationary map is composed, every added coarse
coefficient and its enlarged support must be paid. The fixed-\(E\)
moment (24) is not silently the complete coarse-analytic moment.

## 6. A usable coefficient test and its present limit

For a residual logarithm with the full extraction norm
\(\epsilon_{\rm residual}\), coarse radius \(\rho>0\), and the
source's independent finite-volume prescription, its bound gives
\[
 \rho_{\rm clover}
 \le\sum_{p\le q}|\lambda_{pq}|
 \le81g^2\epsilon_{\rm residual}
                            (462\rho^{-2}+30\rho^{-4}).
 \tag{27}
\]
Thus the explicit sufficient admission test is
\[
 81g^2\epsilon_{\rm residual}(462\rho^{-2}+30\rho^{-4})
                                                    \le c/4.
 \tag{28}
\]
On dependent small tori the actual finite prescription and its stated
larger extraction constant replace the coefficient constant in (27);
the compact identities (8)–(26) themselves are unchanged.

The complete physical reference budget of
[all_depth_reference_budget.md](../../stage40_connected_20261124/extraction/all_depth_reference_budget.md)
contains its actual \(g^{-2}\) classical term. Its full norm is not an
estimate of the matched residual \(\epsilon_{\rm residual}\).
Neither small \(g\), equality of free Hessians, nor positive scalar
signs by themselves verify (28). The actual nonlinear matching and
the complete next-step interaction estimates remain to be proved.

## 7. Exact finite certificate and scope

The accompanying
[verify_positive_clover_completion.py](verify_positive_clover_completion.py)
uses exact rational quaternion matrices for complete noncommuting
SU(2) links on periods one, two and three in all four directions.
It retains all positive links, four labelled clover leaves per
plaquette, all twenty-one channels and wrapped negative edges.
The certificate records:

- support/link maxima \(4/4,\ 7/8,\ 9/12,\ 17/24\);
- exact leaf trace multiplicity four and every local variance identity;
- every full Wilson-minus-clover identity;
- forty-two single-channel signed endpoint cases and six dense
  all-channel signed cases on each torus, hence 144 exact completion
  checks, with zero residual and the quarter-Wilson reserve.

The command actually run is:

~~~sh
python3 -I -B n1/research/stage45_interface_20261124/background/verify_positive_clover_completion.py
~~~

It writes
[positive_clover_completion_certificate.json](positive_clover_completion_certificate.json).
This finite certificate checks algebra and support geometry. It does
not estimate the physical generated coefficients or prove any uniform
analytic source/trajectory statement. The uniform compact identities
and estimates above are proved by their displayed algebra and bounds.
The C15 and C16 criteria remain open, with zero additional points from
this bounded result.
