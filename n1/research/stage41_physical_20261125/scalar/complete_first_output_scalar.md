# The complete scalar coefficient of an actual first blocking output

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, curved_scalar agent.
Task: stage41-physical-20261125,
[Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107),
under Issue 104. Wilson–Majorana route. Scientific input:
2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb, tree
31587ec76d6ec217afda33809b1576a5ffdf16d3.

This bounds the scalar coefficient of the **complete actual one-step
output**, including the frozen Gaussian determinant, stationary fine
Pfaffian, original Haar density, guarded Jacobian, and complete
interacting logarithm. The next positive reference is the original
\(S_{j+1}^{+}\). The physical first step is included because
\(S_0^+=S_W\) exactly and the bare input is in the proved input class.
At later \(j\), the theorem concerns a specified admitted input; it
does not assume that previous physical outputs are admitted.

The resulting scalar GOOD bound is on a tube in **all original link
coordinates about a flat field**. It includes genuinely curved fields
in that tube. It does not identify the tube with the whole intrinsic
small-plaquette domain. All other retained and original-source
coefficients remain in the exact output and require their own next-input
bounds. No criterion or score change is claimed.

## 1. Exact sources and a common physical split

All unqualified source paths in this table are at the scientific input
above. The two open pull-request inputs are explicitly pinned separately.

| Input | Precisely used statement |
|---|---|
| [Exact next-input identity](../../stage45_interface_20261124/background/exact_next_input_bounds.md), equations (1)–(6) | The complete density, its actual frozen Gaussian, the exact \(k(g_j)\), and the unique next interaction \(V_{j+1}\). |
| [Uniform interacting compact component](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb/n1/research/stage40_connected_20261124/compact/uniform_interacting_compact_component.md), Sections 3, 8, 9 | The complete admitted input, actual full compact integral, and connected \(W_{{\rm int},j}\), including all Haar and guarded terms. |
| [All-depth reference budget](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb/n1/research/stage40_connected_20261124/extraction/all_depth_reference_budget.md), equations (1)–(12) | The same \(H_{E,j}(0)\), \(L_{*,j}\), stationary action, complete determinant/Pfaffian budgets, and fine-to-coarse factor 81. |
| [PR94 scalar compensation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9231e7600fb85f9d1bb5622f612910ef1f317d0f/n1/research/stage45_20261124/energy_continuation/scalar/actual_scalar_force_and_energy.md), Sections 2–6 | The actual classical difference, finite-width correction, full two-slot substitution, fine force, and intermediate energy. |
| [PR94 pair reserve](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9231e7600fb85f9d1bb5622f612910ef1f317d0f/n1/research/stage45_20261124/energy_continuation/scalar/pair_reserve_centered_exponential.md), Sections 2–5 | The complete exponential, retaining every fine variable, with one weak reserve per actual link pair. |
| [PR102 complete stationary history](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9dd3e380b1cff43d048212a8c84503d99237a958/n1/research/stage45_curved_history_20261124/complete_grouped_stationary_map.md), Sections 1–6 | The actual curved canonical stationary map and complete connected supports; its \(k=1\) case agrees with the map used above. |
| [Complete Gaussian holonomy factor](../../stage45_energy_rough_20261124/sources/gaussian_holonomy_factor.md), Sections 1–3 | Common gauge-covariant determinant/Pfaffian trace atoms, with all winding supports and the original thermal character. |

The scalar action used by the first three sources is
\(\mathcal S_j=S_j^++\sum_a V_{g_j,a}\), including every normalized
81-path kernel denominator. The matrix \(H_{E,j}(0)\) is the actual
centered real precision frozen during the contour identity, with its
declared positive length cutoff when present. It is **not** replaced
by the stationary Hessian. The fine operator is exactly
\[
 L_{*,j}=D_j^+(U_{*,j})+m_j+Q^\dagger Q .
 \tag{1}
\]
Its signed mass interval, opposite stabilizing interaction, original
source map, and complete compact input are those of the same admitted
step. The remaining interacting logarithm is the one produced by that
step, not a logarithm estimated for a different scalar or fermion
reference.

The PR94 estimate compares stationary values of this same scalar
action with its zero-width action. It changes neither (1) nor the
Gaussian in the physical integral. PR102 supplies stationary fields;
it does not supply a different integration identity for an arbitrary
grouped history. No grouped determinant is inserted into a one-step
formula below.

The complete stationary-action theorem in
[the preceding packet](../../stage41_ward_20261124/scalar/stationary_action_remainder.md),
equations (9)–(15), confirms that the quadratic terminal term is the
full Schur complement and that its nonlinear remainder charges
\(\|z\|_\infty\|z\|_2^2\). Here the stronger one-step coefficient
comparison imported from PR94 is used; it includes the same full
quadratic cancellation at zero width.

## 2. Exact normalized scalar identity, with its full flat factor

The notation \(V_{j+1}(\bar U,0,0)\) means the scalar coefficient of
the full existing interaction. It is computed without deleting any
field, source, contact, or other coefficient from the physical density.
The full \(V_{j+1}(\bar U,\chi,\eta)\) continues to be equation (5)
of the exact next-input source.

Choose a fixed allowed flat field as \(\bar U(0)\), and use the
source's full link chart \(\bar U(z)\) around it. At the flat field,
the actual stationary history is its coherent staircase,
\(S_{j+1}^+(\bar U(0))=0\), and
\(\mathcal S_j(U_{*,j};\bar U(0))=0\). The exact scalar identity is
\[
\begin{split}
 V_{j+1}(\bar U,0,0)
 ={}& k(g_j)V_c
 +\frac{S_{j+1}^+(\bar U)}{g_{j+1}^2}
 -\frac{\mathcal S_j(U_{*,j};\bar U)}{g_j^2}\\
 &-\frac12\operatorname{Tr}\Log H_{E,j}(0)
 +\log\frac{\operatorname{Pf}(CL_{*,j})}{\operatorname{Pf}C}
 +W_{{\rm int},j}(\bar U,0,0).
\end{split}
\tag{2}
\]
Every base dependence in the last line is that of the same exact
split in Section 1. The scalar kernel and measure factor is
\[
\begin{split}
 k(g_j)={}&732\log g_j-610\log2-122\log\pi-6\log3
            +16/g_j^2-4\log Z(4/g_j^2),\\
 Z(t)={}&\sum_{n=0}^{\infty}\frac{(t^2/4)^n}{n!(n+1)!}.
\end{split}
\tag{3}
\]
This retains all 244 nonforest links, 732 gauge coordinates, twelve
retained Majorana coordinates per coarse cell, and the original
normalized-kernel baseline.

The source's convergent logarithm and its accretive reference imply
that \(\rho_{j+1}(\bar U(0),0,0)\ne0\) on this admitted domain.
The exact relative identity is therefore
\[
\begin{split}
 \log\frac{\rho_{j+1}(\bar U(z),0,0)}
               {\rho_{j+1}(\bar U(0),0,0)}
 +\frac{S_{j+1}^+(\bar U(z))}{g_{j+1}^2}
 =V_{j+1}(\bar U(z),0,0)-V_{j+1}(\bar U(0),0,0),\\
 \rho_{j+1}(\bar U(0),0,0)
 =\exp\!\left[k(g_j)V_c-\frac12\operatorname{Tr}\Log H_{E,j}(0)
 +\log\frac{\operatorname{Pf}(CL_{*,j})}{\operatorname{Pf}C}
 +W_{{\rm int},j}(\bar U(0),0,0)\right].
\end{split}
\tag{4}
\]
The second line is evaluated at the same flat background. It is
retained as an exact multiplicative factor. This denominator is a
scalar coefficient of an admitted blocking density; it is not the
signed physical partition function or a critical Ward denominator.

At the identity background use the existing vacuum convention
\[
 e_{j+1}V_c=V_{j+1}(\mathbf1,0,0).
 \tag{5}
\]
Its exponential stays in the full density. At another flat background,
the additional factor is exactly
\(\exp[V_{j+1}(\bar U(0),0,0)-e_{j+1}V_c]\).
A noncentral flat holonomy is not identified with the scalar vacuum.

## 3. Common radii, complete budgets, and the actual next mean

Use the PR94 \(\rho_*\), reduced if necessary to the minimum of its
radius and the positive coarse radii of the compact logarithm and
all-depth reference budget. Retain its
\[
                         \tau=\rho_*/64,\qquad \tau\le1/48.
 \tag{6}
\]
Choose the same support exponent \(a_{\rm ext}\) below every imported
coefficient exponent, including the compact output exponent. Choose
the next component's already existing \(a>0\) smaller, before the
couplings, so that \(1024a\le a_{\rm ext}/2\) and all PR94 action,
mean, force, and pair budgets are available at \(1024a\).
These are reductions of already positive domains, not a new locality
hypothesis. Below the common norm is the complete rooted Taylor norm
in the lattice on which \(V_{j+1}\) lives. That lattice is the fine
lattice for the subsequent integration.

The full scalar reference budget gives
\[
\begin{split}
 \left\|-\frac12\operatorname{Tr}\Log H_{E,j}(0)
 +\log\frac{\operatorname{Pf}(CL_{*,j})}{\operatorname{Pf}C}
 +W_{{\rm int},j}(\,\cdot\,,0,0)\right\|_{\rho_*,{\rm root}}
 \le81\left[
 \epsilon_{{\rm int},j}+\frac12L_{H,{\rm all}}
                  +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right].
\end{split}
\tag{7}
\]
Here \(\epsilon_{{\rm int},j}\), \(L_{H,{\rm all}}\),
\(C_{\rm mean}\), and \(L_{{\rm Pf},{\rm all}}\) are exactly
the existing source constants. Haar and the guarded Jacobian occur
once, inside \(W_{{\rm int},j}\). The bound includes the scalar
constant. Extracting this one coefficient only decreases the already
proved full exterior/source norm; every other coefficient remains
in the full output.

The actual PR94 action differences satisfy
\[
\begin{split}
 \left\|S_{j+1}^+
       -\mathcal S_{j,0}(U_{*,j,0};\,\cdot)\right\|_{\rho_*,{\rm root}}
 &\le163\mathcal M_S,\\
 \left\|\frac{\mathcal S_j(U_{*,j};\,\cdot)
       -\mathcal S_{j,0}(U_{*,j,0};\,\cdot)}{g_j^2}
                  \right\|_{\rho_*,{\rm root}}
 &\le40,\qquad 0<g_j\le1/4,\\
 \|S_{j+1}^{+}\|_{\rho_*,{\rm root}}&\le\mathcal M_S .
\end{split}
\tag{8}
\]
Their minimum total Taylor degrees at every flat background are
respectively three, two, and two. The second line retains the full
finite-width quadratic correction. The first line uses the entire
repeated free Hessian, all its aliases, noises, colors, and winding
transports.

Take two independent original-link slots of radius \(\tau\), the
absolute displacement from the chosen flat field and the right fine
fluctuation. The exact matrix exponential/logarithm composition in
PR94 gives
\[
 e^{3\tau}-1\le4\tau,\qquad
 2[-\log(1-4\tau)]\le9\tau<\rho_*.
 \tag{9}
\]
Thus (7)–(8) hold in these slots with unchanged budgets and degrees.
All substitutions are at the same link and preserve the original
support before the actual mean is inserted.

Use the **actual subsequent canonical stationary map**
\(U_{*,j+1}\). PR94 Section 4, using its explicit all-depth stationary
contraction and absolute-map constants, proves that reducing the
next flat-coordinate domain makes both its anchored and rooted
absolute displacement norms at most any prescribed
\(0<r\le\tau/2\). This includes its constant coefficient and all
remote mean supports. PR102 supplies the same construction with
complete connected supports. We use precisely this reduced domain,
and a right fine slot of radius \(r\). No arbitrary mean is substituted
in place of that stationary field.

For each full supported monomial, a root lies either in its original
support or in a substituted mean factor. At \(r/\tau\le1/2\),
\[
\begin{array}{ll}
 n\,2^{-(n-3)}\le3 &(n\ge3),\\
 n\,2^{-(n-2)}\le2 &(n\ge2),\\
 n\,2^{-(n-1)}\le1 &(n\ge1),\\
 n\,2^{-n}\le1/2 &(n\ge1).
\end{array}
\tag{10}
\]
These inequalities sum every marked placement. They give factors
four, three, and two for series starting in degree three, two, and
one. For an unrestricted series, including its constant, the factor
is at most \(3/2\). No square root of a coefficient budget is used.

## 4. Complete normalized scalar matching on the moving tube

First retain the exact flat factor in (4). After the actual subsequent
mean and full right fine slot are inserted, (7)–(10) give
\[
\begin{split}
 &\left\|V_{j+1}-V_{j+1}(\bar U(0),0,0)
                       \right\|_{{\rm scalar},{\rm GOOD},{\rm root}}\\
 &\quad\le
 \frac{652\mathcal M_S r^3}{g_j^2\tau^3}
 +\frac{120r^2}{\tau^2}
 +\frac{162r}{\tau}
       \left[\epsilon_{{\rm int},j}+\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right]\\
 &\qquad\quad
 +3\mathcal M_S
          \left|\frac1{g_{j+1}^2}-\frac1{g_j^2}\right|
                           \frac{r^2}{\tau^2}.
\end{split}
\tag{11}
\]
The notation on the left selects the scalar coefficients for this
estimate; the function inside the complete density still contains
all its other exterior/source degrees. In particular (11) bounds
the complete scalar value after recentering as well as all fine
Taylor coefficients.

The last term is essential. It is the exact additional interaction
\[
       \left(\frac1{g_{j+1}^2}-\frac1{g_j^2}\right)S_{j+1}^{+}.
 \tag{12}
\]
The action has not been compared at two couplings and then evaluated
as though the couplings were equal.

For the actual gauge-invariant bare input, and for any specified
gauge-invariant admitted input, the full scalar density is invariant
under gauge transformations. The stationary scalar action has the
same invariance. At the identity flat field their difference, namely
the complete last line of (2), has zero first derivative. A
gauge-invariant linear form on one link's full adjoint Lie algebra
vanishes: invariance kills commutators, and the commutators span that
Lie algebra. Applying this to each independent original link proves
the statement without removing any tangent direction.

Consequently at \(\bar U(0)=\mathbf1\), or in a central-flat chart,
the third term on the right of (11) can be replaced by
\[
 \frac{243r^2}{\tau^2}
       \left[\epsilon_{{\rm int},j}+\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right].
 \tag{13}
\]
The zero total linear polynomial may be subtracted from each
supported atom in the same chart, retaining that atom's support.
Its sum is zero, so this reorganization is exact and only removes
zero-total Taylor degrees from a bound. It does not make individual
frozen-base contour atoms gauge invariant.

With the PR94 moving radius \(r=r_c g_j^{3/4}\), \(r_c>0\)
fixed and \(r\le\tau/2\), the first two terms of (11) are exactly
\[
 \frac{652\mathcal M_S r_c^3}{\tau^3}g_j^{1/4}
       +\frac{120r_c^2}{\tau^2}g_j^{3/2}.
 \tag{14}
\]
The general-flat third term is \(162r_cg_j^{3/4}/\tau\) times the
displayed bracket; the central-flat improvement is
\(243r_c^2g_j^{3/2}/\tau^2\) times that bracket.
These inequalities concern the actual normalized scalar output,
including its full one-step fluctuation logarithm.

## 5. The exact vacuum and noncentral flat holonomies

There is a stronger admission form that subtracts only the vacuum
(5) and keeps the entire noncentral flat factor. It does **not**
require atomwise gauge invariance of \(W_{{\rm int},j}\).

Use the periods and \(N_{\min}\) of the existing Gaussian-holonomy
proof. Each of its complete scalar determinant/Pfaffian trace atoms
is gauge invariant on its original connected support. On a flat
field, an atom with fewer than \(N_{\min}\) vertices has no winding
cycle and equals its identity-background value. At support exponent
\(a_{\rm ext}/2\), its exact existing \(a_{\rm ext}\) bound therefore
gives the **rooted** difference estimate
\[
\begin{split}
 &\left\|
 \left[-\frac12\operatorname{Tr}\Log H_{E,j}(0)
       +\log\frac{\operatorname{Pf}(CL_{*,j})}{\operatorname{Pf}C}\right]
             _{\bar U(0)}
 -
 \left[-\frac12\operatorname{Tr}\Log H_{E,j}(0)
       +\log\frac{\operatorname{Pf}(CL_{*,j})}{\operatorname{Pf}C}\right]
             _{\mathbf1}
 \right\|_{\rm root}\\
 &\quad\le162\left[\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right]
                       e^{-a_{\rm ext}N_{\min}/2}.
\end{split}
\tag{15}
\]
For each support, the difference costs at most twice its original
envelope, and
\(e^{(a_{\rm ext}/2)|Y|}
 \le e^{-a_{\rm ext}N_{\min}/2}e^{a_{\rm ext}|Y|}\)
when \(|Y|\ge N_{\min}\). Sum at a fixed root. No sum over all
volume sites is made in (15). Every winding path and temporal sign
remains.

Keep the **entire** \(W_{{\rm int},j}\), including its flat value,
as the small remainder. Its subsequent complete mean composition
costs at most \(3/2\) by (10). The absolute value of its identity
vacuum per coarse site is at most \(81\epsilon_{{\rm int},j}\),
by summing its fine-rooted bound and dividing by \(V_c\).
Assign this field-independent constant once to each coarse site.
At exponent \(a_{\rm ext}/2\) the resulting vacuum subtraction
costs at most \(81e^{a_{\rm ext}/2}\epsilon_{{\rm int},j}\).
The identity vacuum itself remains in (5).

Combining these facts with the nonconstant determinant/Pfaffian
variation gives the actual scalar GOOD bound
\[
\begin{split}
 &\left\|V_{j+1}-e_{j+1}V_c
                 \right\|_{{\rm scalar},{\rm GOOD},{\rm root}}\\
 &\quad\le
 \frac{652\mathcal M_S r^3}{g_j^2\tau^3}
 +\frac{120r^2}{\tau^2}
 +3\mathcal M_S
       \left|\frac1{g_{j+1}^2}-\frac1{g_j^2}\right|
                                    \frac{r^2}{\tau^2}\\
 &\qquad
 +\frac{162r}{\tau}
       \left[\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right]\\
 &\qquad
 +162\left[\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right]
                           e^{-a_{\rm ext}N_{\min}/2}\\
 &\qquad
 +81\left(\frac32+e^{a_{\rm ext}/2}\right)
                                      \epsilon_{{\rm int},j}.
\end{split}
\tag{16}
\]
The term in (15) and the complete \(W_{{\rm int},j}\) have both
been retained. This proves scalar GOOD admission whenever the
explicit right side of (16) is within the allocated scalar part of
the next \(\epsilon_V\). It is uniform in allowed flat holonomies
and volume, for the displayed minimum period. The period condition
is an actual condition; it is not silently imposed on the unchanged
full-induction problem.

The existing compact theorem allows an explicit smaller output
target. Its complete final joined activity norm is at most
\(8A_f\epsilon_{\rm prim}\). Its logarithm is zero at the empty
gas, and its derivative on the radius-\(u_0\) ball is at most
\(\sigma/(2u_0)\), exactly as used in its equation (52).
Integration along the actual activity segment gives
\[
             \epsilon_{{\rm int},j}
              \le\frac{4\sigma A_f}{u_0}\epsilon_{\rm prim}.
 \tag{17}
\]
The compact construction fixes \(A_f,u_0,\sigma\) before its
primitive allocation. Reducing the source's positive
\(\epsilon_{\rm P}\), GOOD radius, mean domain, source radii,
input-interaction allocation and coupling interval by the displayed
source formulas makes the right side of (17) as small as any
specified positive target. At the actual first bare step the
incoming interaction is zero, so its admission is already known.
For later specified admitted inputs, their actual interaction must
meet that smaller allocation. This is not an induction assumption
for unverified physical outputs.

There is no common-atom winding argument for the complete
frozen-base \(W_{{\rm int},j}\) in the cited inputs. Equation (16)
does not make one. Its full flat dependence is paid by the last
term and by (17).

## 6. Complete next force, including unequal couplings

Use the PR94 notation \(\lambda_{\rm root}\) for the complete
right fine-linear coefficient of the scalar compensation in
**action units \(g_j^2\)**. It now includes the entire scalar
coefficient (2), after the actual next stationary mean. Constants,
including all flat and vacuum terms, have zero fine derivative
but retain their exact factors.

The first fine degree removes one of the minimum Taylor degrees.
Counting its original root and every remaining mean root gives
the exact sufficient bound
\[
\begin{split}
 \lambda_{\rm root}
 \le{}&
 \frac{489\mathcal M_S r^2}{\tau^3}
 +\frac{80g_j^2r}{\tau^2}\\
 &+\frac{162g_j^2}{\tau}
       \left[\epsilon_{{\rm int},j}+\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right]\\
 &+2g_j^2\mathcal M_S
       \left|\frac1{g_{j+1}^2}-\frac1{g_j^2}\right|
                                      \frac r{\tau^2}.
\end{split}
\tag{18}
\]
For an unrestricted prefactor fine-linear coefficient, the root
in an original support costs its budget divided by \(\tau\);
all marked mean roots cost at most half that quantity by
\(n2^{-n}\le1/2\). The factor two used in (18) is therefore
sufficient, including a nonzero flat force. In the central-flat,
gauge-invariant case the third term improves to
\[
 \frac{162g_j^2r}{\tau^2}
       \left[\epsilon_{{\rm int},j}+\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right].
 \tag{19}
\]
No stationary equation for the compensation itself is asserted:
its actual nonzero force remains.

For the subsequent Gaussian use its existing reserve
\(\kappa=\min\{\delta_0/(512p),h/(1024\pi^2)\}>0\).
Its fine coordinate is \(v=g_{j+1}\phi\), while the linear
exponent here is divided by \(g_j^2\). The complete ordered-list
linear primitive therefore obeys
\[
\begin{split}
 \frac{g_{j+1}\lambda_{\rm root}}{g_j^2\sqrt\kappa}\le\frac12
 \quad\Longrightarrow\quad
 b_{{\rm linear},{\rm root},{\rm charged}}
 \le
 \frac{4e^{1/4+6\kappa/\delta_0}g_{j+1}}
                          {g_j^2\sqrt\kappa}\lambda_{\rm root}.
\end{split}
\tag{20}
\]
Each original link is selected once; its full remote coefficient
support remains. The next-coarse root conversion, if needed, is
again 81. A factor \(g_{j+1}/g_j\) cannot be omitted.

The distinct completed-square scalar cost also remains:
\[
 \frac{|L(v)|}{g_j^2}
 \le\frac{\kappa|v|^2}{g_{j+1}^2}
             +\frac{g_{j+1}^2|L|_{\rm coefficient}^2}
                           {4\kappa g_j^4},
 \qquad
 \text{rooted constant envelope}\le
             \frac{g_{j+1}^2\lambda_{\rm root}^2}
                           {2\kappa g_j^4}.
 \tag{21}
\]
This retains the full scalar recentering charge. It is not used
in place of the coefficientwise activity estimate (20).

## 7. Complete centered pair energy and its whole exponential

Retain the value and fine-linear term separately. In every
remaining scalar monomial reserve its first two original fine
occurrences, as in PR94, and keep every other fine variable and
remote mean support. On the full intermediate tube
\(0<r\le r_{\rm fixed}\le\tau/2\), use the source's
\(\lambda_{{\rm centered},{\rm root}}\), again in action units
\(g_j^2\). Its sufficient full bound is
\[
\begin{split}
 \lambda_{{\rm centered},{\rm root}}
 \le{}&
 \frac{163\mathcal M_S(2r+r_{\rm fixed})}{\tau^3}
       +\frac{60g_j^2}{\tau^2}\\
 &+\frac{243g_j^2}{2\tau^2}
       \left[\epsilon_{{\rm int},j}+\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right]\\
 &+\frac{3g_j^2\mathcal M_S}{2\tau^2}
       \left|\frac1{g_{j+1}^2}-\frac1{g_j^2}\right|.
\end{split}
\tag{22}
\]
For the new prefactor and coupling terms, reserving the two fine
occurrences costs \(\tau^{-2}\). Every remaining mean and fine
factor has ratio at most one half. The original-support root costs
one and every marked mean root together costs at most one half,
giving \(3/2\). This works even when the prefactor has a nonzero
fine-linear term, because that whole term has already been retained
separately. The classical \(2r+r_{\rm fixed}\) contribution is the
actual PR94 marked energy bound, not a pointwise norm inferred
after integration.

Use precisely the source's pair reserve
\[
 S_a=\left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4,\qquad
 \kappa_0=\min\left\{
 \frac{\delta_0}{4096pS_a},\frac{h}{8192\pi^2S_a}\right\}.
 \tag{23}
\]
The pair incidence sum, rank-six weak matrix, full footprint,
measurable auxiliary extension, and ordered coefficient lists
are unchanged. Since the subsequent Gaussian has width
\(g_{j+1}\), its complete pair conclusion is now
\[
\begin{split}
 &\frac{g_{j+1}^2}{g_j^2}
       \lambda_{{\rm centered},{\rm root},4a}\le\kappa_0/2\\
 &\qquad\Longrightarrow\qquad
 \epsilon_{\rm pair}\le
 \frac{4e^{12\kappa_0/\delta_0}}{\kappa_0}
 \frac{g_{j+1}^2}{g_j^2}
       \lambda_{{\rm centered},{\rm root},4a}.
\end{split}
\tag{24}
\]
The source's \(1024a\) input margin permits the same replacement
of exponents by \(512a,256a\) inside the compact assembly.
The new scalar pieces are included in the existing link and pair
families, so no additional uncounted family of weak matrices is
introduced. All bounds are evaluated with the **same subsequent**
\(h,\delta_0,p\).

Equations (18), (20), (22), and (24) are explicit admission tests
for unequal successive couplings. For equal couplings and
\(r=r_cg_j^{3/4}\), every new prefactor contribution to (20)
has a positive factor \(g_j\) (or \(g_j^{7/4}\) in (19)),
and every new prefactor contribution to (24) has factor \(g_j^2\).
The full classical force in (20) has factor \(g_j^{1/2}\).
The intermediate classical pair term is made small by the
source's fixed positive \(r_{\rm fixed}\). For unequal couplings,
the displayed ratios and the exact difference (12) remain
conditions; no prescribed running sequence is assumed to meet them.

## 8. The prescribed logarithmic coupling sequence

For the prescribed sequence \(g_N^2=K_0/\log N\), as retained in
[the existing ordered-limit audit](../../stage41_ward_20261124/mass/ordered_limit_separation.md),
with the same
fixed \(K_0>0\) and a side-three step from \(N\) to \(N/3\),
there are exact identities
\[
 \left|g_{N/3}^{-2}-g_N^{-2}\right|
       =\frac{\log3}{K_0},\qquad
 \frac{g_{N/3}^2}{g_N^2}
       =\frac{\log N}{\log(N/3)}\le2\quad(N\ge9).
 \tag{25}
\]
The original admitted interval also requires both actual widths
to be at most \(1/4\); for this pair it suffices that
\(\log(N/3)\ge16K_0\). The last term of (11) and (16) is then
exactly bounded by
\[
 \frac{3\mathcal M_S\log3}{K_0}
               \frac{r_c^2}{\tau^2}g_N^{3/2}.
 \tag{26}
\]
Using \(r=r_cg_N^{3/4}\), the complete quantity that must be at
most one half in (20) has the sufficient explicit bound
\[
\begin{split}
 \frac{g_{N/3}\lambda_{\rm root}}{g_N^2\sqrt\kappa}
 \le\frac{\sqrt2}{\sqrt\kappa}\bigg\{&
 \frac{489\mathcal M_Sr_c^2}{\tau^3}g_N^{1/2}
 +\left(80+\frac{2\mathcal M_S\log3}{K_0}\right)
                           \frac{r_c}{\tau^2}g_N^{7/4}\\
 &+\frac{162g_N}{\tau}
       \left[\epsilon_{{\rm int},j}+\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right]
                                      \bigg\}.
\end{split}
\tag{27}
\]
For the complete pair reserve, (22) and (25) give
\[
\begin{split}
 \frac{g_{N/3}^2}{g_N^2}\lambda_{{\rm centered},{\rm root}}
 \le{}&
 \frac{326\mathcal M_S(2r_cg_N^{3/4}+r_{\rm fixed})}{\tau^3}
 +\left(120+\frac{3\mathcal M_S\log3}{K_0}\right)
                                      \frac{g_N^2}{\tau^2}\\
 &+\frac{243g_N^2}{\tau^2}
       \left[\epsilon_{{\rm int},j}+\frac12L_{H,{\rm all}}
                         +C_{\rm mean}L_{{\rm Pf},{\rm all}}\right].
\end{split}
\tag{28}
\]
Thus the new scalar coupling and Gaussian-width terms have explicit
admission tests on the actual prescribed sequence, rather than
on a separately chosen equal-width sequence. These formulas do not
identify \(N\) with a terminal period unless the declared geometry
does so; the winding condition in (16) keeps its actual \(N_{\min}\).
The moving tube, full compact envelope, source and mass conditions
remain distinct.

## 9. What is established and what remains

Equations (4), (11), and (16) give exact normalization and complete
scalar GOOD control for one actual admitted canonical output.
Equations (18)–(24) control its full next force, scalar completion
cost, and centered exponential with all normalized-kernel, Haar,
Gaussian, Pfaffian and interacting scalar terms. The original next
reference \(S_{j+1}^+\) is retained. The identity scalar vacuum and
all noncentral flat-holonomy factors are retained exactly.

The following requirements are still separate:

- The full intrinsic small-plaquette domain is larger than this
  moving full-link tube; no volume-uniform global gauge reduction
  to a flat tube has been proved here.
- A bounded GOOD coefficient norm is not the complete global compact
  envelope \(B_V\), nor a normalized rough-region comparison for
  the generated interaction.
- All retained fermion degrees, every inherited physical source
  descendant and contact, their next radii, and the original Ward
  normalization require their own simultaneous admission bounds.
- The same-coefficient estimates do not determine the physical mass
  or coupling recursion, satisfy a negative critical-mass condition,
  or close a full scale induction.
- The determinant/Pfaffian winding result is not an atomwise
  invariance theorem for frozen-base interacting contour atoms.

The unchanged C15 criterion requires all these components in the
same physical step. The present complete scalar contribution alone
does not satisfy it.

## 10. Exact finite checks

The accompanying verifier checks the coefficient root counts for
all degrees it declares, the unequal-width force and pair scalings,
and the actual SU(2) additive-to-multiplicative Haar/Gaussian
identity on four links with every one of their twelve tangent
coordinates and a fully coupled positive Hessian. It also checks
that changing the external determinant without its interacting
compensation changes the scalar factor. These are finite checks of
normalization and coefficient bookkeeping, not numerical claims
about the original compact integral or its uniformity.

The verifier and its exact counts are recorded in
[verify_complete_first_output_scalar.py](verify_complete_first_output_scalar.py)
and [complete_first_output_scalar_certificate.json](complete_first_output_scalar_certificate.json).
No earlier finite replay is rerun as evidence for this new result.

Executed command:

    python3 -I -B n1/research/stage41_physical_20261125/scalar/verify_complete_first_output_scalar.py

The exact replay passed 65,073 coefficient inequalities through
degree 96; eight Haar/Gaussian cases, each retaining the full
12-by-12 Hessian and all 144 entries; twelve full-coordinate scalar
reconstruction cases; eighteen unequal-width completed-square
cases; and 63 exact logarithmic-sequence ratios \(N=3^n\),
\(2\le n\le64\). Six negative-control families detect the omitted
constant, an unjustified quadratic start, an uncompensated
determinant change, an omitted coupling change, doubled Haar
weight, and an omitted full interacting scalar factor.
