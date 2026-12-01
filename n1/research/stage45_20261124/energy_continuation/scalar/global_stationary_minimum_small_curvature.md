# The actual stationary value is the global compact minimum on the uniform small-curvature domain

**25 November 2026 UTC. Human operator: Li Botao. Author: GPT-6 Astra Pro,
scalar-energy agent. Parent: Issue 72; Wilson–Majorana continuation.
Canonical input: 8316bf4e302d1e3c734f433907e174c983628666,
tree 14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.
Separate AI review is required.**

## 1. Statement for the actual normalized action

Use the canonical positive incoming reference \(S_j^+\), its original
side-three averaged kernel, and the dimensionless scalar action
\[
 \mathcal S_j(U;\bar U)
       =S_j^+(U)+\sum_a V_{g,a}(U,\bar U),
                       \qquad 0<g\le1/4.                 \tag{1}
\]
Here \(a\) in the sum labels the original coarse links. Each \(V_{g,a}\)
is the complete normalized potential in
[variational_scalar_comparison.md](../variational_scalar_comparison.md),
equations (1)–(4). In particular, both Haar denominators and the
separate baseline \(e^{4/g^2}/Z(4/g^2)\) retain their original values.
There is no change to the coupling in (1).

Let \(U_{*,j}\) be the actual full stationary field of
[all_depth_stationary_mean.md](../../../stage40_connected_20261124/compact/all_depth_stationary_mean.md),
equations (20)–(24). On the existing, volume-independent small-curvature
domain \(\delta_{\rm phys}\) specified in Section 2 below, this field
is the global minimum of (1) on the original compact fine-field space,
up to the original forest gauge-orbit variables.

More precisely, let \(F\) be the actual guarded real map of Section 3,
and write the original nonforest links relative to the local staircase
as \(E_{0,e}e^{iv_e\cdot\sigma/2}\), with \(|v_e|\le2\pi\). Then
\[
 \boxed{\displaystyle
 \mathcal S_j(F(v);\bar U)-\mathcal S_j(U_{*,j};\bar U)
     \ge \frac{511h}{256\pi^2}\sum_e|v_e|^2,\qquad
                          h=\frac{c}{13632}.}             \tag{2}
\]
The sum contains every one of the original 244 nonforest links per
coarse cell and all three tangent directions of each link.
The map \(F\) is onto the entire real compact product and \(F(0)=U_{*,j}\).
Thus
\[
 \boxed{\displaystyle
 \min_{\text{all original compact fine fields }U}
       \left\{S_j^+(U)+\sum_aV_{g,a}(U,\bar U)\right\}
       =S_j^+(U_{*,j})+\sum_aV_{g,a}(U_{*,j},\bar U).}       \tag{3}
\]
The root-fixed representative of the minimum is unique. The original
80 forest gauge-orbit integrations per cell are retained. Equation
(3) does not select one gauge orbit in the physical integral.

The curvature bound, \(h\), and the coefficient domains are uniform
in the starting canonical free-family depth \(j\), compatible periodic
volume, \(g\le1/4\), and all allowed coarse holonomies. The statement
requires no bound on the total coarse Wilson action. It applies to
every admitted small-curvature base, not only bases in a coordinate
neighborhood of a flat field.

## 2. The domain already fixed by the complete guarded construction

All constants in this section are the existing constants of
[uniform_interacting_compact_component.md](../../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md),
equations (15), (19)–(23), and its cited stationary theorem. They are
fixed before the volume, starting depth and coupling. No new small
parameter depending on the volume is introduced.

First take the actual stationary domain
\[
\begin{split}
 r_*&=\min\left\{\frac{s_0}{2},
       \frac{s_0^3}{128B_C\mathcal M_S},
       \frac{h s_0^3}{128\mathcal M_S}\right\},\\
 0<\delta_*&\le
    \min\left\{\frac{\delta_{\rm pos}}2,
                         \frac{r_*}{8B_C\mathcal M_F}\right\},\\
 0<\rho_*&\le
    \min\left\{\frac{\rho_I}2,
                         \frac{r_*}{96B_C\mathcal M_F}\right\},
 \qquad
 \delta_{\rm pos}=\frac{c}{6816\pi^2 C_{\rm fin}}.           \tag{4}
\end{split}
\]
The constants \(C_{\rm fin},s_0,B_C,\mathcal M_S,\mathcal M_F,\rho_I\)
are the complete action, force and inverse constants of the cited
stationary theorem; \(h=h_0\) there. In particular \(C_{\rm fin}\)
controls the finite positive list uniformly in its length cutoff.

Reduce \(\delta_*,\rho_*\) by a common positive factor to obtain
\[
\begin{split}
 0<\delta_{\rm pre}&\le\delta_*,
       \qquad 0<\rho_{\rm pre}\le\rho_*,\\
 M&=2B_C\mathcal M_F(\delta_{\rm pre}+12\rho_{\rm pre})
                   \le1/128,\qquad \rho_{\rm pre}\le1/96.  \tag{5}
\end{split}
\]
As in equations (20) and (22) of the compact-component input, put
\[
\begin{split}
 S&=3\rho_{\rm pre}/2+M,\quad j_A=e^S-1,\quad
 L_A=-\log(1-j_A),\quad R_u=12S_{4b}M,\\
 M_A^0&=6e^{132b}L_A,\\
 R_A^0&=6e^{132b}
       \left[12\cdot33^4L_A+\frac{e^S}{1-j_A}R_u\right],\\
 C_A&=\max\{1,M_A^0/r_{\rm sub},3\rho_{\rm pre}/r_{\rm sub}\},\\
 J_{\rm row}^0&=\frac{52515}{2\tau}
                       e^{50625\cdot1024a}M_A^0,\\
 J_{\rm root}^0&=\frac{52515}{2\tau}
                 e^{50625\cdot1024a}(R_A^0+607500M_A^0).
                                                               \tag{6}
\end{split}
\]
Here \(a,b,S_{4b}\) are the existing support exponent, mean-composition
exponent and lattice row-sum constant. The guard radii are exactly
\[
 0<r_1\le\min\{10^{-6},s_0\},\qquad
 \tau=r_1^2,\qquad r_{\rm sub}=r_1/16.                      \tag{7}
\]
The symbols \(M,S\) in (5)–(6) follow the domain construction; they
are not the positive-reference word constant and not the action (1).

Use the actual full-atom moment \(\mathcal M_Q\) and \(D_0\) calculated
in Section 5, and the unchanged strong-cut constants \(p,\delta_0\).
The existing reserve and simultaneous domain choice are
\[
\begin{split}
 \kappa_Q&=\frac1{\mathcal M_Q}
           \min\left\{\frac{\delta_0}{64p},\frac h{128\pi^2}\right\},\\
 0<\theta&\le\min\left\{
 1,\frac{\kappa_Q}{2D_0\mathcal M_Q},
 \frac{\epsilon_{\rm P}\kappa_Q}
 {36e^{1/8}D_0\mathcal M_Q(1+2R_A^0/r_{\rm sub})},
 \frac1{4J_{\rm row}^0},\frac3{4J_{\rm root}^0},
 \frac{s_{\rm aux}}{16r_{\rm sub}},
 \frac{s_{\rm G}}{\rho_{\rm pre}}\right\},\\
 \delta_{\rm phys}&=\frac{\theta}{C_A}\delta_{\rm pre},
       \qquad \rho_{\rm phys}=\frac{\theta}{C_A}\rho_{\rm pre}.
                                                               \tag{8}
\end{split}
\]
The constants \(\epsilon_{\rm P},s_{\rm aux},s_{\rm G}\) are the
already fixed activity and auxiliary-domain constants of that input.
They impose its other simultaneous requirements. For the present
real minimum statement the particular consequences needed are
\[
\begin{split}
 \|A\|_{\rm anchored}&\le\theta r_{\rm sub},\qquad
             \|A\|_{\rm root}\le\theta R_A^0,\\
 J_{\rm row}&\le\theta J_{\rm row}^0\le1/4,\\
 \theta D_0\mathcal M_Q^2
       &\le\frac{\kappa_Q\mathcal M_Q}{2}
                            \le\frac h{256\pi^2}.          \tag{9}
\end{split}
\]
The anchored and rooted displacement bounds include its nonzero
constant coefficient. The original local coarse slots have norm
at most \(\theta r_{\rm sub}\). The domain of the theorem consists
of the real coarse centers whose plaquette chords are at most
\(\delta_{\rm phys}\); \(\rho_{\rm phys}\) is their associated
complete coefficient radius.

## 3. The actual guarded map covers the whole compact cycle

Retain the original local staircase \(E_0\), full stationary field,
and absolute displacement
\[
 A_e=\log[U_{*,j,e}E_{0,e}^{-1}].                           \tag{10}
\]
For real coarse arguments the stationary iteration is real,
so \(A_e\) is in the Lie algebra of \(\mathrm{SU}(2)\).

The guard is precisely that of
[compact_cycle_homotopy.md](../../../stage40_connected_20261124/compact/compact_cycle_homotopy.md),
equations (3)–(7). For every original compact nonforest link set
\[
 b_f(U)=2-\operatorname{Tr}(E_{0,f}^{-1}U_f)
                   =\|1-E_{0,f}^{-1}U_f\|_{\rm op}^2,
 \qquad
 \chi_e(U)=\prod_{f\in\mathcal N(e)}\kappa(b_f(U)).          \tag{11}
\]
Here \(\mathcal N(e)\) is the full symmetric union of nonforest
variables in every original averaged-kernel denominator containing
\(e\), with \(e\) included. Its bound is 1945 links; its complete
declared guard has at most 50625 fine sites. Every path and its
original forest transport is retained. The actual cutoff is
\[
 \kappa(b)=
 \begin{cases}
 1,&b\le\tau,\\
 1-3((b-\tau)/\tau)^2+2((b-\tau)/\tau)^3,
                                  &\tau<b<2\tau,\\
 0,&b\ge2\tau .
 \end{cases}                                                \tag{12}
\]
It is continuously differentiable, with
\(|\kappa'|\le3/(2\tau)\). In particular the guard is defined on
the compact group itself, without a branch choice for \(v\).

Use the actual homotopy
\[
 F_{t,e}(U)=e^{t\chi_e(U)A_e}U_e,\qquad 0\le t\le1,
                         \qquad F=F_1.                    \tag{13}
\]
The map leaves all original forest orbit variables unchanged.
Since every \(\chi_e\) is one at \(U=E_0\),
\(F(E_0)=U_{*,j}\). At rough fields the guards remain exactly (12);
they are not replaced by an unguarded translation.

In the full right-multiplication tangent coordinates the exact
Jacobian matrix of the input is
\[
 \mathcal J_{ef}
   =[\operatorname{Ad}(U_e^{-1})A_e]\otimes d_f\chi_e(U),
       \qquad F_t^*(dU)=\det(1+t\mathcal J)\,dU.             \tag{14}
\]
All three tangent directions remain in (14). The bound in (9)
makes \(1+t\mathcal J\) invertible everywhere for every \(t\).
Thus \(F\) is a continuously differentiable local diffeomorphism
of the full compact product of original \(\mathrm{SU}(2)\) links.

Its image is open by the local inverse theorem and closed by
compactness. The target product is connected, so the image is
the whole product. Moreover, (13) is a homotopy to the identity,
and its Jacobian never vanishes. The local orientation is positive,
its degree is one, and the number of sheets of this compact covering
is one. Consequently \(F\) is a global real diffeomorphism.
The actual finite-kernel denominators remain positive on the real
cycle, including when an arithmetic path average vanishes. The
complex pole-free homotopy and its exact determinant are already
proved in the cited input.

## 4. Exact finite-cutoff action identity, with the complete tail force

For any finite length \(L\) retaining the fixed core and local atoms,
split the exact positive reference as
\(S_j^+=S_{j,\le L}^++S_{j,>L}^+\). The actual stationary field,
displacement (10), and map (13) are those of the full action (1)
for every \(L\). They are never recomputed for the truncated action.

Use the actual retained physical atoms, including the full normalized
kernel, and the functions \(P_i,T_i,Q_i\) of
[all_depth_guarded_action_matching.md](../../../stage40_connected_20261124/compact/all_depth_guarded_action_matching.md),
equations (2)–(4). Its notation \(Q_i\) denotes the whole difference
between the guarded centered atom and its local-staircase centered
atom. The tail is exactly
\[
\begin{split}
 T_{{\rm tail},L}(v)
   ={}&S_{j,>L}^+(F(v))-S_{j,>L}^+(U_{*,j})\\
      &-\left(S_{j,>L}^+
          (U_{*,j}e^{iw\cdot\sigma/2})\right)^{(1)}[v].
                                                               \tag{15}
\end{split}
\]
The superscript \((1)\) is the full homogeneous fine-linear Taylor
part. The stationary constant and this entire linear force are
included in (15).

Only the sum of the retained and tail linear parts vanishes, by the
stationary equation of the full action. Direct addition gives the
exact identity, for every \(L\),
\[
\begin{split}
 \mathcal S_j(F(v);\bar U)-\mathcal S_j(U_{*,j};\bar U)
   =S_{E,j,\le L}(v)
        +\sum_{i\ {\rm retained}}Q_i(v)+T_{{\rm tail},L}(v).
                                                               \tag{16}
\end{split}
\]
This is equation (5) of the guarded-action input, evaluated at the
chosen real coarse field. No local force from a finite truncation
has been set to zero.

The finite positive comparison is equation (10) of
[all_depth_relative_centering.md](../../../stage40_connected_20261124/compact/all_depth_relative_centering.md).
Its equations (11)–(13), under (4)–(8), give for every finite \(L\)
\[
\begin{split}
 S_{E,j,\le L}(v)
   &\ge 2h\sum_e\|1-e^{iv_e\cdot\sigma/2}\|_{\rm op}^2\\
   &\ge \frac{2h}{\pi^2}\sum_e|v_e|^2,
                         \qquad |v_e|\le2\pi.              \tag{17}
\end{split}
\]
The second line is the exact chord inequality
\(2\sin(|v_e|/4)\ge |v_e|/\pi\).
The remaining finite-support atoms are nonnegative.
The constants in (17) are independent of both \(L\) and \(j\).
The staircase itself is not assumed stationary.

## 5. Sum every actual guarded atom before taking the limit

For every retained atom, the full coefficient envelope in equation
(7) of the guarded-action input gives
\[
 |Q_i(v)|\le
      \theta D_0 M_i\sum_{e\in W_i}|v_e|^2,
       \qquad D_0=\frac{16}{r_1^2}(2+8/r_1).              \tag{18}
\]
This bound covers all principal angles. When every original field
in the full guard \(W_i\) is at most \(r_1/4\), the guard is one
and the exact fine degrees zero and one have been removed. When
one field exceeds \(r_1/4\), that field pays the three complete
terms defining \(Q_i\), including the full linear term, because
all principal angles are below eight. Thus (18) is not confined
to a fine Taylor ball.

The budgets \(M_i\) belong to the actual physical gauge-word and
kernel list. They are independent of \(L\). The full moment,
including every guard, local coarse fill and fine coordinate,
is the one calculated in equations (8)–(9) of that input:
\[
\begin{split}
 K&=81\cdot607500,\\
 \mathcal M_{\rm kernel}
   &=81\sqrt{512}\,(59292+1)e^{13122a_{\rm filled}},\\
 \mathcal M_Q&=K^2(\mathcal M+\mathcal M_{\rm kernel}),
             \qquad a_Q=a_{\rm filled}/K,\\
 \sup_x\sum_{i:x\in Y_i}
     e^{2a_Q|Y_i|}\sqrt{M_i}(D_i+1)&\le\mathcal M_Q .
                                                               \tag{19}
\end{split}
\]
Here \(\mathcal M\) is the explicit filled positive gauge moment
in equation (16b) of
[weak_energy_trace_and_fixed_angle.md](../../../stage40_connected_20261124/compact/weak_energy_trace_and_fixed_angle.md);
\(Y_i\) contains the full guard \(W_i\), and \(D_i\) counts its
original real fine coordinates. This moment is proved for the actual
atom list. It is not inferred by taking square roots of an
unspecified analytic norm.

For each original fine link \(e\), use its filled-support root in
(19). Since \(D_i+1\ge1\) and the support weights are at least one,
\[
 \sum_{i:e\in W_i}M_i
   \le\left(\sum_{i:e\in W_i}\sqrt{M_i}\right)^2
   \le\mathcal M_Q^2.                                     \tag{20}
\]
Repeated word occurrences and winding paths have already been
counted in \(M_i\) and the moment (19). Therefore (18)–(20) imply,
uniformly for every finite retained list,
\[
\begin{split}
 \left|\sum_{i\ {\rm retained}}Q_i(v)\right|
   &\le\sum_e|v_e|^2
                  \sum_{\substack{i\ {\rm retained}\\e\in W_i}}
                         \theta D_0 M_i\\
   &\le\theta D_0\mathcal M_Q^2\sum_e|v_e|^2\\
   &\le\frac h{256\pi^2}\sum_e|v_e|^2.                    \tag{21}
\end{split}
\]
The last step is exactly the existing choice (9).

This is a real scalar energy sum at a fixed admitted coarse field.
The full displacement is evaluated using its complete convergent
coefficient series. The remote-root multiplier
\(1+2R_A^0/r_{\rm sub}\) is needed for the separate rooted activity
estimate of that series; it does not enlarge the fine integration
footprint \(W_i\) in this pointwise sum. We do not infer a complete
generated-interaction coefficient estimate from (21).

## 6. The complete tail tends to zero, including its constant and linear terms

Keep the actual tail parameters of Section 4 of the guarded-action
input:
\[
\begin{split}
 &m_t=\sigma_+-2a_t-3s_t>0,\qquad
 B_t=48A^2e^{8a_t+12s_t}T_1(e^{-m_t/2}),\\
 &0<r_t\le s_t/16,\qquad
                2r_{\rm sub}+r_t\le s_t/2,\\
 &C_t=K(1+2R_A^0/r_{\rm sub}).
                                                               \tag{22}
\end{split}
\]
Here \(A,\sigma_+,T_1\) are the unchanged positive-word tail
constants and geometric sum. The complete bound, already proved
after the actual mean composition and full fine differentiation, is
\[
 \|T_{{\rm tail},L}\|_{{\rm env},{\rm root}}
       \le C_t(2+8/r_t)B_t\,e^{-m_t(L-8)/4}.                \tag{23}
\]
The two constant terms in (15) contribute the factor two, and the
entire linear term contributes \(8/r_t\). Thus (23) includes the
rough principal-angle contribution that a raw action-tail bound
would miss. All remote mean supports are included.

At any fixed compatible finite volume every supported atom has a
fine-site root. Summing the rooted bound over the original fine
sites gives
\[
 |T_{{\rm tail},L}(v)|
   \le81\,(\text{number of coarse cells})\,
      C_t(2+8/r_t)B_t\,e^{-m_t(L-8)/4}
                   \ \longrightarrow\ 0.                 \tag{24}
\]
This convergence is uniform in all original compact fine fields
at that fixed volume. The factor counting the volume is displayed;
no volume-uniform total-tail limit is asserted or needed.

Substitute (17) and (21) into the exact identity (16):
\[
\begin{split}
 \mathcal S_j(F(v);\bar U)-\mathcal S_j(U_{*,j};\bar U)
   &\ge\left(\frac{2h}{\pi^2}
                    -\frac h{256\pi^2}\right)\sum_e|v_e|^2
                       +T_{{\rm tail},L}(v)\\
   &=\frac{511h}{256\pi^2}\sum_e|v_e|^2
                       +T_{{\rm tail},L}(v).
                                                               \tag{25}
\end{split}
\]
Take \(L\) to infinity at fixed physical \(g\), volume, coarse field,
and original compact configuration \(v\). The left side, mean, map
and constant in (25) are identical for every \(L\). Equation (24)
proves (2).

This is a limit of exact decompositions of the same full action,
not a limit changing its regulator or a replacement of the retained
tail by a fixed \(g^6\) error. In particular no error survives that
could compete with an arbitrarily small nonzero \(\sum_e|v_e|^2\).
Since the resulting constant and domain never depend on the fixed
volume, (2) holds with those same constants at every compatible
finite volume.

At \(e^{iv_e\cdot\sigma/2}=-1\), one may choose any principal axis
with \(|v_e|=2\pi\). Individual centered linear pieces can depend
on that choice. Their complete sum in (16) is exactly zero by the
full stationary equation, and the physical map (11)–(13) is a
function of the compact field itself. The inequality is valid for
every such representative. No principal-coordinate boundary term
or compact configuration is discarded.

## 7. Consequences and exact remaining scope

Surjectivity of the actual map in Section 3 applies (2) to every
original compact fine configuration. Its right side vanishes
only at the staircase preimage \(v=0\). This proves (3) and the
uniqueness of its root-fixed representative.

The right side of (3) is the complete stationary scalar function.
Equation (1) of
[all_depth_reference_budget.md](../../../stage40_connected_20261124/extraction/all_depth_reference_budget.md)
therefore supplies the actual variational scalar, on every admitted
small-curvature base chart, with the complete analytic bound
\[
 \left\|
 \min_U\left\{S_j^+(U)+\sum_aV_{g,a}(U,\bar U)\right\}
 \right\|_{{\rm fine\ root}}
                 \le2\mathcal M_S.                        \tag{26}
\]
In (26), the norm means the analytic extension of the real minimum
given by (3). It does not mean minimizing a complex action.
Its constant coefficient, all original orientation channels, all
mean supports and winding paths remain. Converting the root to
the next coarse lattice gives the existing sufficient bound
\(162\mathcal M_S\).

Combined with the separately proved
[global variational comparison](../variational_scalar_comparison.md),
the same actual scalar obeys, on all compact coarse configurations,
\[
 \frac c{7501}S_W(\bar U)
 \le\min_U\left\{S_j^+(U)+\sum_aV_{g,a}(U,\bar U)\right\}
 \le9(c+M_{\rm gauge}^2+1)S_W(\bar U),                      \tag{27}
\]
and on its uniform small-curvature domain is precisely the analytic
local function in (26). Here \(M_{\rm gauge}\) is the same positive
reference constant as in the comparison note, distinguished from the
displacement constant \(M\) in (5).

The earlier
[bounded-total-action chart argument](../step/global_minimum_stationary_chart.md)
remains a valid independent sufficient criterion. Equations (2)–(3)
remove its volume-dependent chart restriction for this canonical
one-step scalar.

This result identifies the actual global variational reference with
its local analytic branch on the full admitted curvature domain.
It does not by itself give a positive finite-support cut decomposition
of that newly generated reference, admit it as the next incoming
canonical reference, or bound the complete compensation and source
activities on a later physical step. The intermediate scalar
coefficient estimates in
[actual_scalar_force_and_energy.md](actual_scalar_force_and_energy.md)
and
[pair_reserve_centered_exponential.md](pair_reserve_centered_exponential.md)
retain their stated flat-tube scope. A real coercivity inequality
for (1) does not extend their coefficient norm to curved tubes.
All exact Gaussian determinants, Haar factors, the full Majorana
Pfaffian, source translations and induced interactions remain in the
original physical density.

There is no claim here of uniform iteration for the actual interacting
history, a signed mass trajectory, or completion of C15. The frozen
Wilson score remains 40.

## 8. Provenance and verification

The proof uses the following immutable canonical-input blobs:

| Input | Git blob |
| --- | --- |
| compact/all_depth_guarded_action_matching.md | 8f32c9255fc776bf007c4073af1d63a7a9aa94d2 |
| compact/all_depth_relative_centering.md | da2d98cb2e9dd074ebb4e0b5a6936fca75580022 |
| compact/compact_cycle_homotopy.md | 429570b79834236de30297935413da8b197e912a |
| compact/uniform_interacting_compact_component.md | 48ebb8f7a62e39833bffa066a3c3ae8a52c4f951 |
| compact/weak_energy_trace_and_fixed_angle.md | 3e6a42ea34d40670d06f85e62a97b60b3af45aa8 |
| compact/all_depth_stationary_mean.md | a61cdece1bd80c217f6f532f1fdc7458f3509e22 |
| extraction/all_depth_reference_budget.md | 820b6055b6aa2d59342483af6e4b3637ee023bbe |

All paths in this table are under
n1/research/stage40_connected_20261124/. The exact source equalities,
global energy bounds, common atom moments, Jacobian domain and complete
centered-tail estimate were read directly. The arithmetic in (25) is
the exact identity \(2-1/256=511/256\); the substantive verification
is the analytic finite-\(L\) argument, not a finite-volume numerical
test.

The concurrent PR 71 input at
9936bbf2469acf8295cfacbb925a3bef6c35e0a1, file
n1/research/c15_axis_quartic_20261125/continuation/nonlinear/nonlinear_variational_reference.md,
blob f8fb9a64c1bc4e0d685a731d35a81d7a7fb13ada, was also read.
It treats the full zero-width variational history at fixed depth,
with depth-dependent chart constants. The proof above instead uses
the existing actual finite-width guarded action for one canonical
incoming \(S_j^+\), with constants uniform in that starting canonical
depth. No lemma or changed normalization from the concurrent note
is imported.
