# The complete stationary map of a fixed grouped scalar history

24 November 2026, Pacific date. Human operator: Li Botao. Author:
ChatGPT, GPT-6 Astra Pro, coordinating agent. Task
stage45-curved-history-20261124, [Issue 96](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/96),
under parent Issue 72. Scientific input:
`22fc7463f74da9aeb68d1882bbc27232365b4a8d`.

This constructs the actual analytic stationary point of the canonical
positive scalar reference followed by a fixed number of its original
normalized kernels. Every intermediate gauge field remains a variable
in the stationary equation. All constant and nonconstant coefficients
of the solution have complete connected background supports.

The solution is determined by the full stationary equation, with the
coherent staircase as the zero of its local coordinate chart. Its fine
force vanishes by the equation proved below. It is a local minimum in its
explicit chart; no assertion of a global minimum, arbitrary-cut
stability at that shifted point, or membership of a generated
interacting scalar action is made.

## 1. Exact input, coordinates and normalization

Use the complete positive input `S_j^+`, with the source constants
`c`, `A`, `M`, `N`, `sigma_+`, and `C_fin` unchanged. The exact input
definitions are:

- [Positive reference and its full Fourier square](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_20261124/reference/positive_compact_reference.md),
  equations (6)–(10).
- [Complete word budgets and positive localization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_connected_20261124/compact/positive_reference_localization.md),
  equations (1)–(15).
- [Actual one-step stationary construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage40_connected_20261124/compact/all_depth_stationary_mean.md),
  including its normalized-kernel analytic budget and rooted contraction.
- [Complete connected inverse](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22fc7463f74da9aeb68d1882bbc27232365b4a8d/n1/research/stage35_followup_20261124/sources/finite_support_inverse_logarithm.md),
  whose block-dimension dependence is derived explicitly in Section 4.

Let `k >= 1`, `L = 3^k`, and keep the complete history
`U_0,...,U_k`, with the terminal field `U_k = bar U(z)` fixed.
Perform precisely the original nested forest change of variables.
The original orbit variables and their unit-mass Haar integrals stay
in that exact change of variables. No additional restriction of the
physical gauge or Majorana fields is made.

At level `i < k`, use the coherent staircase `E_(k-i)(bar U(z))`
and its full nonforest coordinates:
\[
 U_{i,e}=E_{k-i}(\bar U(z))_e
                 \exp(iu_{i,e}^a\sigma^a/2).
 \tag{1}
\]
The index `a` in (1) is the existing three-generator Pauli index.
Every staircase link is either identity or one terminal coarse
link. The nested coherent identity holds for every complex terminal
field. It does not replace any integrated `U_i` by its staircase.

Let every actual kernel width satisfy `0 < g_i <= 1/4`, and retain
the original starting width `g_0`. Use their actual extrema
`g_max` and `g_min`. As in the preceding fixed-group theorem, the
dimensionless scalar action is obtained by multiplying the physical
exponent by `g_max^2`:
\[
 \mathcal S_j(z,u)=
 \frac{g_{\max}^2}{g_0^2}S_j^+(U_0)
 +\sum_{i=0}^{k-1}\frac{g_{\max}^2}{g_i^2}
                         \sum_a V_{g_i,a}(U_{i+1},U_i).
 \tag{2}
\]
The index `a` on a kernel in (2) labels its existing coarse link,
not the Pauli index in (1). Every `V_g` is the actual normalized
potential, including its field-dependent Haar denominator. The
kernel constants multiplying `exp(-mathcal S_j/g_max^2)` remain
exactly those in equation (3) of the
[frozen normalization identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/51eed26cea31f52bb42cce5756032b9149c377b2/n1/research/stage45_energy_rough_20261124/background/fixed_group_scalar_precision.md).
They are independent of the fine coordinates and are not dropped
from the density.

The complete incoming Majorana polynomial, opposite stabilizer,
external sources, contacts and higher interactions multiply that
density unchanged. They are not part of the scalar stationary
equation (2), and this theorem does not bound their translated norm.

The new [curved precision theorem](curved_relative_precision.md)
supplies, in these same units,
\[
 h_{{\rm rel},L}
   =\frac{(2/\pi)^{12}}
          {9842304\,k^2\,156492^{k-1}},\qquad
 h_0=\frac{h_{{\rm rel},L}}2,\qquad
 \delta_{\rm pos}
   =\frac{h_{{\rm rel},L}}
      {\pi^2(g_{\max}^2/g_0^2)C_{\rm fin}}.
 \tag{3}
\]
For every real terminal center whose plaquette chords are at most
`delta <= delta_pos`, its complete physical coherent Hessian is
at least `h_0 I`. The physical constant and the complete fine-linear
force were subtracted only to prove that bound. They remain in (2).
For the full `S_j^+` used here, take the limit of the finite positive
length splits: all Hessian word moments converge absolutely and
the lower bound is independent of that split. Thus (3) applies
to the full action, not to a truncated replacement.

All constants below are uniform in the starting canonical depth,
the compatible volume and allowed holonomies, for fixed `k` and
fixed bounds on the displayed coupling ratios. If those ratios
are allowed to vary, their dependence remains explicit. No running
coupling comparison is assumed.

## 2. Complete action and force budgets in terminal-cell units

Use the source's rooted coefficient norm with supports now measured
in terminal `L`-cells. Every history scalar coordinate in one cell
belongs to its complete matrix block. Its exact dimension is
\[
                       \frac{732(81^k-1)}{80}.
 \tag{4}
\]
This is a packing of every original nonforest coordinate, not a
selection of modes. The background still has at most twelve
terminal-link coordinates per cell.

A complete starting word of length `ell` visits a connected set
of at most `ell+1` terminal cells. This includes both ends of
each terminal link used by its staircase factors. For a prescribed
terminal root, there are at most `L^4(ell+1) <= 2L^4 ell`
possible translated starting anchors for each nonconstant word.
The constant coefficient of an atom keeps that atom's full
declared support. This is the same support convention as the
source theorem; it is not assigned empty support.

Set, using the source's names for the positive analytic radii,
\[
 \begin{split}
 s_0&=\min\{1/15360,\sigma_+/96\},\\
 b_0&=\min\{\sigma_+/1296,\log2/6561\},\\
 m_0&=\sigma_+-2b_0-12s_0>0,
 \qquad q_0=e^{-m_0}.
 \end{split}
 \tag{5}
\]
Use independent fine and terminal coarse component radii `2s_0`.
Each starting word then has majorant `exp(6s_0 ell)`, because
its local staircase factor and its fine exponential are counted
separately. The support weight costs `exp(b_0(ell+1))`.

The exact two length moments needed below are
\[
 \begin{split}
 T_1(q)&=\frac{32q(1+q)^7}{(1-q)^9}
               +8\left(\frac{1+q}{1-q}\right)^8,\\
 T_2(q)&=\frac{64q(1+q)^6(1+16q+q^2)}{(1-q)^{10}}
       +\frac{512q(1+q)^7}{(1-q)^9}
       +64\left(\frac{1+q}{1-q}\right)^8.
 \end{split}
 \tag{6}
\]
They are respectively the first and second moments of
`2(|y|_1+|z|_1)+8`, summed over all ordered integer pairs on
the periodic cover. No winding label is discarded.

At kernel level `i`, a fixed terminal cell meets at most
`81 (L/3^(i+1))^4` possible kernel anchors. The factor 81
comes from its radius-one current-cell neighborhood. The
complete kernel support is contained in at most 81 terminal
cells. Its two integrated levels are actual `U_i` and `U_(i+1)`;
both factors in (1) are retained. Their independent analytic
slots lie within the original normalized-kernel majorant at
radius `4s_0 <= 1/3840`, where its complete potential norm is
below one, uniformly for the widths in Section 1. Summing all
four link directions and all levels gives the exact upper-count sum
\[
             324\sum_{r=0}^{k-1}81^r
                         =\frac{324(81^k-1)}{80}.
 \tag{7}
\]
This includes the field-dependent normalized denominator; it
does not use an unnormalized chord in its place.

The source's full-square coefficient budget, the root conversion
above and (7) give the following sufficient full rooted action
budget at support exponent `b_0`:
\[
 \boxed{\displaystyle
 \mathcal M_S=
 \frac{g_{\max}^2}{g_{\min}^2}
 \left\{
 2L^4e^{9b_0+48s_0}
       [12A^2T_1(q_0)+48c+192]
 +\frac{324(81^k-1)}{80}e^{81b_0}
 \right\}.}
 \tag{8}
\]
The factor `exp(b_0)` beyond the original eight-edge moment
pays the extra support site. The factor `2L^4` includes every
terminal-cell root placement. Equation (8) uses the full
`S_j^+` square; it is not a bound obtained by replacing it
by a finite core and silently omitting its tail.

Write `F_j(z)` for the complete fine derivative of (2) at zero,
and `H_E(z)` for its complete fine Hessian there. Every actual
kernel has zero fine derivative at the coherent history,
including derivatives in its intermediate coarse field.
This identity holds also for complex `z`: all its 81 coherent
paths equal its coherent coarse link, their relative determinant
is one, and every first Pauli variation has zero trace.
Thus `F_j` comes only from the initial reference.

The physical-minus-relative word identity inserts at most two
factors `E_p` or `E_p^(-1)`. At coarse radius `rho <= s_0`,
their entire defect coefficient norm obeys
\[
              \delta+e^{6\rho}-1\le\delta+12\rho.
 \tag{9}
\]
Apply the complete first-derivative count of the source theorem
to each word, including all three generator coordinates and its
actual support. The same terminal-root conversion gives
\[
 \begin{split}
 \mathcal M_F={}&
 \frac{g_{\max}^2}{g_0^2}
 2L^4e^{9b_0+48s_0}
       [48A^2T_2(q_0)+1536c+3072],\\
 \|F_j\|_{\rm root}&\le
                          \mathcal M_F(\delta+12\rho).
 \end{split}
 \tag{10}
\]
This bounds every fine force component and every terminal
coarse Taylor coefficient before integration. The value
`mathcal S_j(z,0)` is an exact coarse-dependent physical
scalar. It has not been made constant or removed.

## 3. The actual complex Hessian domain

Extract the complete fine quadratic degree from (8). A
sufficient scalar-entry row, column and rooted bound at
coarse radius `s_0` is
\[
                       H_0=\max\{1,2\mathcal M_S/s_0^2\}.
 \tag{11}
\]
The sum over scalar entries dominates the norm of each
complete block (4). Every endpoint and background argument
remains in its original connected support.

At the real center, (3) gives `H_E(0) >= h_0 I`.
Every term of `H_E(z)-H_E(0)` has positive coarse degree.
Consequently the explicit radius
\[
                 \rho_H=s_0\min\{1/2,h_0/(4H_0)\}
 \tag{12}
\]
gives
\[
 \|H_E(z)-H_E(0)\|\le h_0/4,
                 \qquad \operatorname{Re}H_E(z)\ge3h_0I/4.
 \tag{13}
\]
Here `Re` is the Hermitian part of the full complex Hessian.
The coefficient bound (11), not a pointwise real estimate,
justifies the whole complex polydisc in (13).

## 4. Complete inverse with the actual history block size

For this application set
\[
 c_H=h_0/2,\qquad \beta_H=b_0/2,
 \qquad \lambda_H=2H_0^2/c_H,
 \qquad q_H=\sqrt{1-c_H^2/(4H_0^2)}.
 \tag{14}
\]
Assign each Hessian atom length `2|Y|`, where `Y` is its
complete connected terminal-cell support. A twice-traversed
spanning tree verifies the endpoint and support bounds in
the connected inverse theorem. Equations (11) and (13)
verify its coefficient and accretivity hypotheses.

The source inverse theorem used at most twelve internal
coordinates. Here its block row Hilbert–Schmidt inequality
is instead
\[
 \sum_y\|(S^n)_{xy}\|_{\rm op}^2
       \le\frac{732(81^k-1)}{80}\,\|S^n\|_{
       \rm op}^2.
 \tag{15}
\]
All coordinates counted in (4) remain. The endpoint range
has at most `(2n ell+1)^4` terminal cells. Cauchy–Schwarz
and the source's complete accretive polynomial bound
`||S^n|| <= q_H^n` therefore replace only its block-dimension
factor `sqrt(12)` by `sqrt(732(81^k-1)/80)`.

Define explicitly
\[
 \begin{split}
 B_\ell&=
 \frac{\sqrt{732(81^k-1)/80}\,(2\ell+1)^2}{\lambda_H}
                  \frac{1+q_H}{(1-q_H)^3},\\
 t_\ell&=eH_0e^{-\beta_H\ell/2}.
 \end{split}
 \tag{16}
\]
Choose the least integer `ell >= 16` satisfying
\[
 H_0e^{-\beta_H\ell}\le c_H/2,
                         \qquad t_\ell B_\ell\le1/32.
 \tag{17}
\]
Then choose the least integer `N_H >= 1` satisfying
\[
 \sqrt{732(81^k-1)/80}\,(2N_H\ell+1)^2q_H^{N_H}
                                                    \le1/32.
 \tag{18}
\]
These choices are finite: their exponential factors have
strictly positive decay, while the displayed prefactors
are polynomial. They depend on the actual fixed-group
input constants, not on the total lattice volume.

Set
\[
 \begin{split}
 V_H&=(4N_H\ell+3)^4,
 &\rho_I&=\rho_H/(48V_H),\\
 a_I&=\min\{1,\beta_H/4,\log(4/3)/V_H\},\\
 J_\ell&=16eH_0e^{-\beta_H\ell/4}
 \frac{1+11e^{-\beta_H/4}+11e^{-\beta_H/2}
                                  +e^{-3\beta_H/4}}
      {(1-e^{-\beta_H/4})^5}.
 \end{split}
 \tag{19}
\]
There are still at most `12V_H` **background** variables
in this finite box. The history block size does not change
that count: only the terminal field is a Taylor argument.
Thus `rho_H/(48V_H)` is the source's valid Cauchy radius.
Every finite polynomial coefficient keeps its complete box.
The Cauchy factor is below two; its support factor is at
most `4/3`.

For completeness, the exact inverse construction keeps all
Hessian atoms of length at most `ell` in `H_(E,ell)` and
all others in `R_ell`. Put
\[
 S=I-H_{E,\ell}/\lambda_H,\qquad
 T=\lambda_H^{-1}\sum_{n=0}^{N_H-1}S^n.
 \tag{20}
\]
This is an intermediate identity on the full matrix, not
a restriction of its physical field space. Equations
(13), (17) and the source's norm calculation give
`||S|| <= q_H`. No individual path expansion is made before
this cancellation is used. The Cauchy argument just given
and the complete long-atom row bound yield
\[
 \operatorname{row}(T)\le\tfrac83B_\ell,
 \quad \operatorname{row}(S^{N_H})\le\tfrac1{12},
 \quad \operatorname{row}(R_\ell)\le t_\ell,
 \quad \operatorname{root}(R_\ell)\le J_\ell.
 \tag{21}
\]
The numerical `1/12` in (21) comes from `(8/3)/32`.
It is not an internal dimension and is unchanged.

The exact product is
\[
 H_E T=I+(-S^{N_H}+R_\ell T),\qquad
 C_E=H_E^{-1}
   =T\sum_{n=0}^{\infty}(S^{N_H}-R_\ell T)^n.
 \tag{22}
\]
The error's complete coefficient row is at most `1/6`.
All its products have connected supports because they meet
at contracted full history endpoints. The series therefore
converges absolutely in the stated row and rooted norms.

Conversion from an operator-norm block to all its scalar
entries costs at most the square of (4). The resulting
explicit bounds are
\[
 \begin{split}
 R_C={}&\left[\frac{732(81^k-1)}{80}\right]^2
                        \frac65\frac83B_\ell,\\
 R_C^{\rm root}={}&
 \left[\frac{732(81^k-1)}{80}\right]^2
 \left\{
 \frac65V_H\frac83B_\ell
 +\frac{36}{25}\frac83B_\ell
  \left[\frac{V_H}{12}
              +(J_\ell+t_\ell V_H)\frac83B_\ell\right]
 \right\},\\
 B_C={}&R_C+R_C^{\rm root}.
 \end{split}
 \tag{23}
\]
The `V_H/12` in (23) is the rooted bound for `S^(N_H)`
from (21). It also is not divided by the history dimension.
The bound `B_C` includes roots in either the inverse atom
or the field atom on which it acts.

## 5. The actual complete nonlinear stationary equation

Use the source's complete rooted field-valued series:
each output history coordinate belongs to every declared
support of its coefficient. The norm sums every output
scalar coordinate, every terminal coarse Taylor coefficient
and every connected support, with exponent `a_I` and radius
at most `rho_I`. Its anchored norm is no larger.

The complete force has the exact Taylor identity
\[
 \nabla_u\mathcal S_j(z,u)
      =F_j(z)+H_E(z)u+\mathcal N_j(z,u),
 \tag{24}
\]
where the last term has all fine degrees at least two.
No force component has been discarded. At rooted field
norm at most `r <= s_0/2`, the full action budget (8)
gives exactly the same dimension-independent coefficient
count as in the source contraction:
\[
 \begin{split}
 \|\mathcal N_j(z,u)\|_{\rm root}
                      &\le9\mathcal M_S r^2/s_0^3,\\
 \|\mathcal N_j(z,u)-\mathcal N_j(z,v)\|_{\rm root}
                      &\le32\mathcal M_S r
                              \|u-v\|_{\rm root}/s_0^3.
 \end{split}
 \tag{25}
\]
The sum in (8) already includes every history coordinate.
There is no additional factor of the block dimension in
this scalar coefficient calculation. For action degree
`n >= 3`, the complete marked-leg counts obey
\[
 n2^{-(n-3)}\le3,\qquad
 n(n-1)2^{-(n-3)}\le6,\qquad
 n(n-1)(n-2)2^{-(n-3)}\le16.
 \tag{26}
\]
Roots in the original atom and in a substituted field
give `3+6=9`. For a difference, roots in the original
atom, the difference leg and another substituted leg
give `6+6+16=28 <= 32`. All unions meet at their actual
scalar slots, so every remote coarse support is retained.

Choose the explicit positive field radius
\[
 r_*=
 \min\left\{\frac{s_0}{2},
       \frac{s_0^3}{128B_C\mathcal M_S},
       \frac{h_0s_0^3}{128\mathcal M_S}\right\},
 \tag{27}
\]
and the actual real and complex terminal domains
\[
 \begin{split}
 0<\delta_*&\le
 \min\left\{\frac{\delta_{\rm pos}}2,
             \frac{r_*}{8B_C\mathcal M_F}\right\},\\
 0<\rho_*&\le
 \min\left\{\frac{\rho_I}2,
             \frac{r_*}{96B_C\mathcal M_F}\right\}.
 \end{split}
 \tag{28}
\]
For a real center of curvature at most `delta_*`, form
the exact iteration
\[
 u^{(0)}=0,\qquad
 u^{(n+1)}=-C_E
                [F_j+\mathcal N_j(z,u^{(n)})].
 \tag{29}
\]
Equations (10), (23) and (28) give
`||C_E F_j|| <= r_*/4`. Equations (25) and (27) give
a nonlinear Lipschitz factor at most `1/4`, and value
at radius `r_*` at most `9r_*/128`. Thus (29) maps
the full closed rooted ball strictly into itself.

It has a unique analytic limit in that ball satisfying
the complete equation
\[
 \boxed{\begin{split}
 \nabla_u\mathcal S_j(z,u_{*,j}(z))&=0,\\
 \|u_{*,j}\|_{\rm root}
       &\le2B_C\mathcal M_F(\delta_*+12\rho_*).
 \end{split}}
 \tag{30}
\]
No iteration variable is set to a different reference
mass, and no intermediate gauge field is omitted.
Reality of the action and of iteration (29) gives a
real solution for real terminal fields in the chart.

The same second marked-leg estimate bounds the Hessian
change along the solution by
`32 mathcal M_S r_*/s_0^3 <= h_0/4`.
Together with (13), the full stationary Hessian satisfies
\[
 \operatorname{Re}\nabla_u^2
       \mathcal S_j(z,u_{*,j}(z))\ge h_0 I/2.
 \tag{31}
\]
For real arguments this proves a strict local minimum
on the stated chart. In physical exponent units its
precision is at least `h_0/(2g_max^2)`.

## 6. Admission of this actual stationary history to the intrinsic fermion domain

There is a concrete common subdomain with the already proved
[intrinsic complete covariance theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/intrinsic_linear_covariance.md).
Use precisely its `sigma`, `S_1`, `S_2`, and integer `K`,
defined in its equations (3)–(5). Choose a positive `epsilon`
satisfying its exact bound
\[
 \varepsilon\le
 \frac{1}
 {5232K[8S_1(e^{-\sigma})+8S_2(e^{-\sigma})+288]L^2}.
 \tag{32}
\]
Further reduce the positive domains in (28) so that
\[
 \begin{split}
 \delta_*&\le
       \min\{\varepsilon/8,
                    \varepsilon/(32B_C\mathcal M_F)\},\\
 \rho_*&\le
       \min\{\varepsilon/96,
                    \varepsilon/(384B_C\mathcal M_F)\}.
 \end{split}
 \tag{33}
\]
All these reductions preserve the complete fixed point
proved above. For real `z` in this domain, the actual
terminal curvature is at most
`delta_*+12rho_* <= epsilon/4`, by the same four-link
coarse word estimate as (9). Each coherent refinement
has either an identity elementary plaquette or the
corresponding transported terminal plaquette. Its
curvature therefore has the same bound.

Equations (30) and (33) give the complete coefficient
bound `||u_*||_root <= epsilon/8`. In particular, every
real history link satisfies
\[
 \|U_{*,i,e}-E_{k-i}(\bar U(z))_e\|_{
       \rm op}\le |u_{*,i,e}|/2\le\varepsilon/16.
 \tag{34}
\]
The terminal field is unshifted. Telescoping the four
unitary factors of a starting plaquette gives
\[
                  \|I-U_{*,0,p}\|_{\rm op}
                     \le\varepsilon/4+4\varepsilon/16
                     =\varepsilon/2.
 \tag{35}
\]
The coherent three-edge identity holds at every level.
Telescoping its three actual child factors and its actual
parent edge therefore gives
\[
 \left\|U_{*,i+1}(x,\mu)
 -U_{*,i}(3x,\mu)U_{*,i}(3x+\widehat\mu,\mu)
                      U_{*,i}(3x+2\widehat\mu,\mu)
 \right\|_{\rm op}
                    \le4\varepsilon/16=\varepsilon/4.
 \tag{36}
\]
The last-level estimate only improves because the
terminal displacement is zero. Repeated occurrences
on a small torus are counted separately in (35)–(36).
No plaquette or intermediate edge is omitted.

Thus the **actual canonical stationary history**, not
just its coherent approximation, satisfies both
fundamental hypotheses (2) of the cited theorem.
For its complete zero-current-reference-mass matrix
and conditional mean, in that source's unchanged
normalization, one consequently has
\[
               \|\mathcal A^{-1}\|\le654L,
                  \qquad\|\mathcal M\|\le1962\sqrt L.
 \tag{37}
\]
This is an application to an explicitly proved input.
Every stabilizer and opposite interaction, complete
Majorana coordinate, original source and source contact
retains the source theorem's exact dictionary. A current
reference mass of zero is not identified with the
microscopic interacting critical mass. Equations
(35)–(37) make no probability or source-normalization
claim for histories away from the stationary point.

## 7. What this closes, and what it does not

The theorem supplies the actual connected stationary
map and its complete coefficient norm for the full
canonical grouped scalar history (2). The scalar value
`mathcal S_j(z,u_*(z))` and every normalization remain.
The complete fine-linear term cancels only after the
full stationary equation (30) is used, with all its
history levels included.

No arbitrary-cut conclusion at this shifted point
follows from (31). The curved positive-cut theorem
was centered at the coherent history. Its guarded
composition and all compensating scalar/source terms
must still be transported with their complete supports.
Nor is a strict local minimum a proof that it is the
global compact minimum.

Most importantly, the input in (2) is precisely the
known canonical `S_j^+`. This result does not show that
a previously generated interacting scalar output is
that reference, that its exact difference meets the
admitted energy budget, or that every next radius is
preserved. The original physical source/composite
hierarchy, signed normalization on the critical mass
domain and Ward-defined interacting trajectory remain
separate requirements. B08, C14 and C15 receive no
completion credit from this theorem alone.
