# Exact all-depth guarded action, weak long envelopes, and the centered tail

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This matches the full stationary mean of the positive gauge reference
to the finite positive scalar comparison. The latter need not be
stationary. Every homogeneous linear term is retained until the full
stationary equation cancels their sum. The long analytic action factors
use weak trace charges; their entire support is not assigned a worst-case
rough-cut rank cost.

The inputs are the proved positive localization, curved local centering,
actual all-depth mean, coefficient-energy exponential, and weak-trace
notes in this directory. The compact contour itself is the same exact
absolute guarded homotopy: its only possible scalar singularities are
the original finite averaged-kernel denominators, already protected there.
The new long gauge words are entire.

## 1. Full stationary mean and a finite nonstationary comparison

For a real coarse center let \(E_0\) be its actual local staircase. Use
the complete mean of
[all_depth_stationary_mean.md](all_depth_stationary_mean.md), and retain
its full absolute logarithm
\[
 A_e(z)=\log[U_{*,j,e}(z)E_{0,e}^{-1}],\qquad
 U_e=E_{0,e}e^{iv_e\cdot\sigma/2},\qquad
 F_e(z,v)=e^{\chi_e(v)A_e(z)}U_e.
 \tag{1}
\]
The constants of \(A_e\) are included. The real cutoff depends only
on the original local integration coordinates.

Split the complete positive reference exactly as
\(S_j^+=S_{j,\le L}^++S_{j,>L}^+\), retaining all core and local
atoms. Add the complete normalized kernel to the first term. Let
\(s_i\) run over precisely these retained physical atoms and kernel
atoms. These are their actual functions before the auxiliary curvature
compensations used to prove positivity. For independent displacement
slots \(A\), define
\[
\begin{split}
 P_i(z,A,w)&=s_i(z,e^A E_0e^{iw\cdot\sigma/2}),\\
 T_i(z,A,v)&=s_i(z,F_A(v))-P_i(z,A,0)-P_i^{(1)}(z,A;v),\\
 Q_i(z,A,v)&=T_i(z,A,v)-T_i(0,0,v).
\end{split}
 \tag{2}
\]
The superscript \({}^{(1)}\) always means the full homogeneous linear
fine Taylor part. In particular the constant is not subtracted twice.

The positive local staircase comparison is exactly
\[
                 S_{E,j,\le L}(v)=\sum_{i\ \mathrm{retained}}T_i(0,0,v).
 \tag{3}
\]
Its proof gives on-site coefficient \(2h\), with
\(h=c/13632\), and nonnegative finite-support remainder atoms.
Its strong positive cuts have Hessian gap at least \(h\), independently
of \(L\) and \(j\).

For the entire tail define, with the same complete linear convention,
\[
\begin{split}
 T_{\rm tail}(z,v)={}&S_{j,>L}^+(F(z,v))-S_{j,>L}^+(U_{*,j}(z))\\
 &-\left(S_{j,>L}^+(U_{*,j}(z)e^{iw\cdot\sigma/2})\right)^{(1)}[v].
\end{split}
 \tag{4}
\]
The actual mean solves the stationary equation of the **full** positive
reference plus the actual kernel. Therefore the retained and tail linear
parts cancel only in their complete sum. Direct addition yields
\[
 \boxed{\displaystyle
 \mathcal S_j(z,F(z,v))-
                  \mathcal S_j(z,U_{*,j}(z))
   =S_{E,j,\le L}(v)
        +\sum_{i\ \mathrm{retained}}Q_i(z,A(z),v)
        +T_{\rm tail}(z,v).}
 \tag{5}
\]
The full mean action on the left is the exact external scalar factor.
No force from a nonstationary truncated reference is assumed zero.

## 2. Uniform complete energy envelopes for long retained atoms

Choose the fixed positive radii
\[
 r_1\le\min\{10^{-6},s_0\},\qquad
 \tau=r_1^2,\qquad r_{\rm sub}=r_1/16,
 \tag{6}
\]
where \(s_0\) is no larger than the radius used for the actual positive
pair moment in the weak-energy note. Take independent displacement and
local coarse slots at doubled radius \(2r_{\rm sub}\), separately
from the fine Taylor radius \(r_1\). The exact kernel argument in the
first-step scalar proof still has its 128 budget on this smaller domain.

For a gauge atom, its entire Wilson-word majorant supplies an individual
budget \(M_i\) for both expressions in (2), before substitution and
before the supremum over real compact variables. The budgets used in the
weak-energy note may be enlarged by the finite kernel budget and used
here. In particular they dominate the physical word budget and its
independent doubled slots. The pair bound (13) of that note is larger
than the required physical budget; it includes both the fine and coarse
word exponents with room to spare.

Use the actual mean theorem to reduce curvature and coarse radius
simultaneously so that the complete anchored absolute displacement is at
most \(\theta r_{\rm sub}\), and its rooted norm is at most
\(\theta R_A^0\), for one fixed unreduced bound \(R_A^0\). The local
coarse slots have the same radius ratio \(\theta\). Every term of
\(Q_i\) has positive total degree in these independent slots, so every
coefficient, including coefficients descended from \(A(0)\), gains
at least one factor \(\theta\).

Let \(W_i\) contain the complete guards of all fine variables of atom
\(i\), together with its local staircase coarse-cell fill. If every
one of its real fields has \(|v_e|\le r_1/4\), all guards equal one.
The full fine degrees zero and one have been removed, and the fine
coefficient bound gives \(M_i\theta r_1^{-2}\sum_{W_i}|v_e|^2\).
Otherwise one field has squared norm above \(r_1^2/16\); the three
terms of (2) are bounded by \(M_i\theta\), \(M_i\theta\), and
\(8M_i\theta/r_1\), since all principal coordinates have magnitude
below eight. Thus a common global individual coefficient energy envelope is
\[
 \boxed{\displaystyle
 |Q_i(z,A(z),v)|_{\rm env}
       \le\theta D_0 M_i\sum_{e\in W_i}|v_e|^2,
             \qquad D_0=\frac{16}{r_1^2}(2+8/r_1).}
 \tag{7}
\]
The real compact coordinates used for the near/far choice are independent
of the coarse Taylor coefficients. This is a sum of separate coefficient
envelopes, not a bound only on the real part of the full action.

## 3. The actual guard moment and weak trace charge

A conservative enlargement constant from an original fine support to
its complete guarded and coarse-filled support is
\[
                              K=81\cdot607500.
 \tag{8}
\]
The symmetric guard incidence gives the same factor for a new root.
One may bound the number of real coordinates in the enlarged integrated
footprint by \(K\) times the original conservative coordinate count.
The number of actual variables is unchanged; this is only a diagonal
envelope and support overestimate.

Let \(\mathcal M\) be the already filled positive gauge moment from
(16b) of the weak-energy note. To make the independent kernel slot
budget explicit, group the four physical kernels at one coarse anchor.
Their budget is at most \(4\cdot128=512\), their original one-cell
collar has 6561 fine sites and at most 59292 real coordinates, and a
fixed root belongs to collars of at most 81 anchors. Thus the following
additional moment pays those physical kernel factors, even if some of
their positive-comparison terms were already counted in \(\mathcal M\):
\[
             \mathcal M_{\rm kernel}
               =81\sqrt{512}\,(59292+1)e^{13122a_{\rm filled}}.
 \tag{8a}
\]
An explicit larger moment for the budgets in (7), their enlarged
footprints, and their complete finite supports is
\[
             \mathcal M_Q=K^2(\mathcal M+\mathcal M_{\rm kernel}),
                       \qquad a_Q=a_{\rm filled}/K.
 \tag{9}
\]
One factor \(K\) counts roots, and one pays the possible coordinate
count increase in \(D_i+1\); the support exponent is reduced once.
The inherited exponential path decay remains strictly positive.
Equation (9) overcounts the already performed fill, which is harmless.

Reserve, for example, the following part of the available weak precision:
\[
 \kappa_Q\mathcal M_Q\le
       \min\left\{\frac{\delta_0}{64p},
                         \frac{h}{128\pi^2}\right\},
 \qquad
 \kappa_i=\frac{\kappa_Q\sqrt{M_i}}{D_i+1},
                 \qquad W_i^{\rm energy}=2\kappa_i I_{W_i}.
 \tag{10}
\]
Here \(\delta_0\) and \(p\) are the actual uniform strong-cut Gaussian
constants; no numerical first-step value is silently reused. The other
weak GOOD factors receive separate portions of the same reserve. The
sum over all selected (10) is uniformly small before any overlap grouping.

If
\[
                         \theta\le
                    \frac{\kappa_Q}{2D_0\mathcal M_Q},
 \tag{11}
\]
the energy-exponential ratios are all at most one half. The complete
coefficient sum of the factors \(e^{-Q_i/g^2}-1\), after their weak
trace charges, has the rooted bound
\[
 \boxed{\displaystyle
 \frac{4e^{1/8}\theta D_0\mathcal M_Q}{\kappa_Q}
                \left(1+\frac{2R_A^0}{r_{\rm sub}}\right).}
 \tag{12}
\]
Roots in \(W_i\) are paid by (9). For a root inside a substituted
stationary atom, mark its actual displacement slot. The independent
doubled radius pays every choice through \(n2^{-(n-1)}\le1\), and
the rooted map contributes \(R_A^0/r_{\rm sub}\). The displayed factor
two also covers the copied mean slots in the value and linear
subtractions. The exponential coefficient series adds the geometric
derivative at ratio at most one half, giving four. Every resulting
support includes all fine variables and every attached coarse argument.

For a prescribed positive activity target \(\varepsilon_Q\), add
\[
 \theta\le
 \frac{\varepsilon_Q\kappa_Q}
 {4e^{1/8}D_0\mathcal M_Q(1+2R_A^0/r_{\rm sub})}.
 \tag{13}
\]
All these bounds are uniform in depth and in the number of retained long
atoms. Their moment cost is the trace bound of the weak-energy theorem,
never the strong rough rank charge for the whole long support.

## 4. Complete coefficient cost of the centered tail

Choose fixed positive raw support and analytic radii
\(a_t,s_t\) with \(m_t=\sigma_+-2a_t-3s_t>0\). Apply the complete
positive-tail word estimate (17) of the localization theorem at these
radii, and denote its explicit prefactor by
\[
              B_t=48A^2e^{8a_t+12s_t}T_1(e^{-m_t/2}).
 \tag{14}
\]
The entire raw tail coefficient budget is at most
\(B_t e^{-m_t(L-8)/4}\), uniformly on every compact real fine field.

Choose independent substitution and fine-derivative radii small enough
that
\[
                   2r_{\rm sub}+r_t\le s_t/2,
                       \qquad 0<r_t\le s_t/16,
 \tag{15}
\]
and reduce the actual full displacement to the previously required
smaller slot norm. All original supports are guarded and filled using
(8). Choose the final support exponent so that this finite enlargement
is paid by \(a_t\), and so that the complete mean support reserves are
available. These are fixed positive reductions, independent of \(L\).

The original-support and marked-slot root argument gives the sufficient
full composition factor
\[
                        C_t=K\left(1+\frac{2R_A^0}{r_{\rm sub}}\right).
 \tag{16}
\]
One way to verify it is to perform the guard enlargement first, costing
at most \(K\), then compose the complete absolute displacement series
at its doubled slot radius. A root either lies in the enlarged original
support or in a marked displacement slot. The same
\(n2^{-(n-1)}\le1\) bound sums all such slots. The local staircase
arguments are already in the coarse-cell fill. This also applies to the
full-mean value and to its fine Taylor polynomial; no cutoff is composed
through a nonlocal mean.

At fine component radius \(r_t\), the entire homogeneous linear
coefficient sum of a composed tail atom is at most its full budget
divided by \(r_t\). On the original real compact cycle all fine
components have magnitude below eight. The three terms of (4) therefore
obey the complete rooted compact coefficient bound
\[
 \boxed{\displaystyle
 \|T_{\rm tail}\|_{\rm env,root}
        \le C_t(2+8/r_t)B_t e^{-m_t(L-8)/4}.}
 \tag{17}
\]
This is the required derivative and principal-angle cost. Applying only
the raw tail bound would not have established (17). The full stationary
constant and every remote mean support belong to the coefficient envelope.

Now choose the actual integer cutoff
\[
 L(g)=\left\lceil\max\left\{
 4N+8,\quad
 8+\frac4{m_t}\log\!\left[
 \frac{\max\{1,C_t(2+8/r_t)B_t\}}{g^8}\right]
                                     \right\}\right\rceil.
 \tag{18}
\]
Then
\[
                     \boxed{\|T_{\rm tail}/g^2\|_{\rm env,root}
                                                        \le g^6.}
 \tag{19}
\]
The tail may therefore remain as a globally bounded complete logarithmic
interaction. Its ordered exponential, all scalar constants, all linear
terms in (4), and all source multiplications are retained. It needs no
extra quadratic Gaussian envelope. Its positive long-word sum was never
discarded from the physical action.

## 5. Compact normalization and the remaining uniform component inputs

The scalar comparison in (3) has the exact on-site normalization at
coefficient \(h=c/13632\). The sum of the compact growth from (10)
uses only a fixed fraction of this confinement. The same explicit Haar
integral therefore yields, for a fixed GOOD angle \(r>0\), the per-cell
bound
\[
 \left(\frac{\pi^3}{2\sqrt2}\right)^{244}
                 \exp[-h r^2/(2\pi^2g^2)].
 \tag{20}
\]
All strong cut matrices are supported in the actual length-\(L(g)\)
collars. Their spatial and determinant costs have the explicit logarithmic
growth proved by the localization theorem. Equations (12) and (19) add
uniform complete weak/interaction charges, not larger cut collars for
remote coarse supports.

The all-depth global Majorana reference, its full guarded source factors,
the admissible interacting input class, and the uniform finite Gaussian
core must be inserted with their own actual constants. Equations (5),
(12), and (19) supply the missing scalar matching for that assembly.
They do not prove actual output-to-next-input membership or a running
trajectory. Every compact topology and every original field/source
variable remains in the same exact identities.
