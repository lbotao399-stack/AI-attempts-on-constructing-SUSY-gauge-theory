# Exact next-input identity and quantitative admission bounds

**24 November 2026. Human operator:** Li Botao. **AI author:** ChatGPT
GPT-6 Astra Pro, background-locality agent. **Task:**
stage45-complete-interface-20261124. **Route:** Wilson–Majorana.
**Input:** a573a6a4aab8412655530317e6e4fae2dac7e617.
**Live task:** [Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74),
child of [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).

This note fixes the exact output-to-next-input identity, retains its
normalization, and gives explicit tests for its scalar, fermion-radius
and global-envelope requirements. It also proves a sharper
mass/kinetic coefficient bound that does not charge scalar
\(g^{-2}\) reference terms to fermionic coefficients. A conditional
shift estimate gives a concrete route to preserving one fermion radius
at every step. No actual physical trajectory or C15/C16 completion is
claimed.

## 1. The complete output and the next reference

At an admitted step \(j\), retain the actual stationary field
\(U_{*,j}\), the actual frozen real Gaussian Hessian \(H_{E,j}(0)\),
fine reference inverse \(G_{*,j}=L_{*,j}^{-1}\), and original averaged
block \(Q\). The Hessian is the positive centered reference chosen
in the compact assembly, with its declared length cutoff if present.
It is frozen at the real coarse base during the contour identity;
it is not identified with the Hessian at \(U_{*,j}\). The full
stabilized fine operator is
\[
 L_{*,j}=D_j^+(U_{*,j})+m_j+Q^\dagger Q.
 \tag{1}
\]
The signed mass and every reference compensator have precisely the
source domain and sign in
[uniform_interacting_compact_component.md](../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md).
Let \(W_{{\rm int},j}\) be that theorem's complete interacting
output logarithm, including all original source contacts and all
higher retained degrees.

The exact split in section 8 of the uniform interacting component,
with sections 1–5 of
[all_depth_reference_budget.md](../../stage40_connected_20261124/extraction/all_depth_reference_budget.md),
gives, on its established nonvanishing analytic domain,
\[
 \begin{aligned}
 \log\rho_{j+1}(\bar U,\chi,\eta)
 ={}&k(g_j)V_c-\frac{\mathcal S_j(U_{*,j};\bar U)}{g_j^2}
       -\frac12\operatorname{Tr}\Log H_{E,j}(0)\\
 &+\log\frac{\operatorname{Pf}(CL_{*,j})}{\operatorname{Pf}C}
       -\frac12\chi^TC
              (3\mathbf1-3QG_{*,j}Q^\dagger)\chi
       +W_{{\rm int},j}(\bar U,\chi,\eta).
 \end{aligned}
 \tag{2}
\]
Here \(V_c\) is the actual number of coarse sites; \(\chi\) is the
full retained Majorana field and \(\eta\) denotes the full original
source family. The branches in (2) are those fixed by the source
reference theorem. This is not a pointwise division by a physical
source-dependent Pfaffian.

The scalar normalizer is the exact per-cell quantity
\[
 \begin{split}
 k(g_j)={}&732\log g_j-610\log2-122\log\pi-6\log3\\
         &+16/g_j^2-4\log Z(4/g_j^2),\\
 Z(t)={}&\sum_{n=0}^{\infty}\frac{(t^2/4)^n}{n!(n+1)!}.
 \end{split}
 \tag{3}
\]
The factors count 244 nonforest links, 732 real gauge variables and
twelve retained Majorana coordinates per coarse cell. The original
source reference contacts already occur in \(W_{{\rm int},j}\);
adding them again to (2) would double count them. The entire Gaussian
determinant in this split is \(H_{E,j}(0)\). Its analytic real-base
family is bounded by the all-depth reference theorem, but that family
is not substituted for the frozen Gaussian during the contour
integration. The complete original Haar density and guarded pullback
remain inside \(W_{{\rm int},j}\).

For comparison only, the distinct first-step stationary split in
[complete_reference_budget.md](../../stage40_connected_20261124/extraction/complete_reference_budget.md)
uses the stationary multiplicative Hessian \(H_{v,j}\) and the exact
coordinate identity
\[
 -\tfrac12\operatorname{Tr}\Log H_{v,j}
   =-\tfrac12\operatorname{Tr}\Log H_{u,j}
                              +\sum_e\log J(u_{*,j,e})
 \tag{4}
\]
where \(H_{u,j}\) is the stationary additive Hessian. Equation (4)
does not describe the determinant in (2). If only that external
determinant is changed to the stationary one while all other external
factors are kept, exact equality requires replacing the interacting
logarithm by
\[
 W_{{\rm int},j}^{\rm stationary}
   =W_{{\rm int},j}
       -\tfrac12\operatorname{Tr}\Log H_{E,j}(0)
       +\tfrac12\operatorname{Tr}\Log H_{v,j}.
\]
Any further Haar transfer requires its own exact compensating term.
The established bound on \(W_{{\rm int},j}\) is not automatically a
bound on this alternative logarithm. The remainder of this note uses
only the actual frozen split (2).

Choose the proposed next reference parameters
\(g_{j+1},m_{j+1}\), the positive scalar reference \(S_{j+1}^+\),
and the full stabilized fermion reference \(D_{j+1}^+\).
Then the interaction required by the exact density, before extracting
any explicit vacuum coefficient, is uniquely the following function
on the domain of (2):
\[
 \boxed{\begin{aligned}
 V_{j+1}={}&W_{{\rm int},j}+k(g_j)V_c
       +\frac{S_{j+1}^+(\bar U)}{g_{j+1}^2}
       -\frac{\mathcal S_j(U_{*,j};\bar U)}{g_j^2}\\
 &-\frac12\operatorname{Tr}\Log H_{E,j}(0)
       +\log\frac{\operatorname{Pf}(CL_{*,j})}{\operatorname{Pf}C}\\
 &+\frac12\chi^TC
       \left[D_{j+1}^+(\bar U)+m_{j+1}
                    -(3\mathbf1-3QG_{*,j}Q^\dagger)\right]\chi .
 \end{aligned}}
 \tag{5}
\]
Indeed substituting (5) in
\[
 \rho_{j+1}
  =\exp[-S_{j+1}^+/g_{j+1}^2
       -\tfrac12\chi^TC(D_{j+1}^++m_{j+1})\chi+V_{j+1}]
 \tag{6}
\]
recovers every term of (2) with its original sign.

An extracted scalar vacuum \(e_{j+1}V_c\) can be displayed outside
the interaction only with its exact multiplicative factor
\(\exp(e_{j+1}V_c)\) retained in (6). The scalar evaluation used to
define \(e_{j+1}\) does not remove any coefficient from the functional.
Likewise the positive curvature stabilization in \(D_{j+1}^+\)
appears with its opposite, positive quadratic sign inside (5).
It occurs exactly once.

The all-twenty-one-channel completion of
[positive_clover_completion.md](positive_clover_completion.md) applies
to the gauge coefficients of (5), after this reference subtraction.
It changes the reference and interaction by its exact equation (13).
It does not assert that the new reference continues to have the old
free Hessian, stationary map or complete coarse coefficient constants;
those inputs must be recomputed for the changed reference.

## 2. Fermionic parameter bounds without scalar charges

The full extraction bound includes the vacuum, stationary scalar action,
Haar determinant and Pfaffian logarithm. Each of these four pieces of
(2) has retained fermion degree zero. Consequently none contributes to
the six mass or forty derivative tests. Only
\[
 -\tfrac12\chi^TC(3\mathbf1-3QG_{*,j}Q^\dagger)\chi
                         +W_{{\rm int},j}
 \tag{7}
\]
contributes.

At the common source exponents and retained radius two, the actual
fine-rooted bound from the all-depth reference theorem is
\[
 C_{\chi,{\rm all}}
      =72e^{4b}+18\cdot216^2\Lambda_{\rm guard}.
 \tag{8}
\]
Thus, with exactly the source's fine-to-coarse factor 81, a sufficient
coarse-rooted coefficient input for these fermionic tests is
\[
 \epsilon_{{\rm fermion},j}
          =81(\epsilon_{{\rm int},j}+C_{\chi,{\rm all}}).
 \tag{9}
\]
On the independent finite-volume prescription, applying its unchanged
trace and first-moment estimates to (7) gives the complete bounds
\[
 \boxed{
 |m_{j,\Gamma}|\le\epsilon_{{\rm fermion},j}/2,\qquad
 |z_{j,\Gamma,\mu}|
              \le\epsilon_{{\rm fermion},j}/(2a_{\rm ext}).}
 \tag{10}
\]
All six allowed mass matrices and all forty derivative matrices are
retained. The actual small-volume prescription remains the one in the
source; (10) is not substituted for its different prescribed bound.
No scalar \(2{\cal M}_S/g_j^2\) or \(k(g_j)\) is needed in (9).
This improvement follows from exact Grassmann degree and does not
require changing a coefficient or a field.

The bounds (9)–(10) are finite uniform parameter budgets, not the
signed mass admission or a tuning condition. A specified physical
mass parameter and any allowed counterterms must be matched to (5);
all unmatched mass/kinetic channels remain in its exact interaction.
In particular, an upper bound on \(|m_{j,\Gamma}|\) does not solve a
physical renormalization equation for \(m_{j+1}\).

## 3. Sharp transfer between complete fermion radii

Use the source rooted coefficient norm: each connected support \(Y\)
has weight \(e^{a|Y|}\), a retained monomial of degree \(n\) has weight
\(h^n\), and every coarse and original-source coefficient is summed
absolutely at its stated positive radii. Every retained site has
twelve Majorana coordinates. Therefore, for every nonzero monomial
supported in \(Y\),
\[
                              n\le12|Y|.
 \tag{11}
\]
No spinor components are removed or identified in this count.

For \(h_{\rm in}\ge h_{\rm out}>0\), keeping or decreasing every
other radius, termwise coefficient comparison gives
\[
 \boxed{
 a_{\rm out}-a_{\rm in}
                  \ge12\log(h_{\rm in}/h_{\rm out})
 \quad\Longrightarrow\quad
 \|F\|_{a_{\rm in},h_{\rm in}}
                        \le\|F\|_{a_{\rm out},h_{\rm out}}.}
 \tag{12}
\]
The proof is the exact inequality
\[
 e^{a_{\rm in}|Y|}h_{\rm in}^n
 \le e^{[a_{\rm in}+12\log(h_{\rm in}/h_{\rm out})]|Y|}
                                                   h_{\rm out}^n.
 \tag{13}
\]
For \(h_{\rm in}\le h_{\rm out}\) it suffices that
\(a_{\rm in}\le a_{\rm out}\).

The factor twelve is sharp for this complete norm, even after the
sixty-eight matching tests. To see this, choose a connected support of
\(N\) distinct sites and the full top exterior monomial of the twelve
Majorana coordinates at each site, in the source's canonical
Grassmann ordering. Give its single coefficient
\(\epsilon e^{-a_{\rm out}N}h_{\rm out}^{-12N}\).
Its old rooted norm is exactly \(\epsilon\); its new norm is exactly
\[
 \epsilon\exp\left[
      \bigl(a_{\rm in}-a_{\rm out}
                  +12\log(h_{\rm in}/h_{\rm out})\bigr)N\right].
 \tag{14}
\]
This monomial is even, and its full color-volume form is gauge invariant
because \((\det\operatorname{Ad}U)^4=1\). It obeys the temporal sign
because its degree at each site is twelve. Every scalar and quadratic
matching test vanishes on it; the full extraction retains it in the
remainder. A translation-invariant family is obtained by summing all
translates and dividing the coefficient by the number of translates
through one root; the ratio (14) is unchanged. This is a test
interaction in the complete algebra, not a restriction of the physical
field theory.

If the exponent in (14) is positive, no volume-independent constant
can give the reverse norm implication. Thus this is an obstruction
to a proposed norm inference, not evidence that the actual physical
output has such a coefficient.

For the currently accepted component, the recorded output radius is
two, whereas the next input of its equation (12) uses
\[
 h_{\rm fine}=\sqrt{2\Lambda}+\Lambda(432\sqrt3+1)+1,
                 \qquad\Lambda\ge1.
 \tag{15}
\]
Its finite covariance construction, equation (36) of
[all_depth_finite_covariance_core.md](../../stage40_connected_20261124/quartic/all_depth_finite_covariance_core.md),
requires
\[
 \sigma\le a/(8K_N),\qquad K_N\ge1,\qquad a\le1/20736.
 \tag{16}
\]
At the recorded output exponent \(\sigma/2\),
\[
 a_{\rm out}\le1/331776,\qquad
 12\log(h_{\rm fine}/2)>12\log2\ge6.
 \tag{17}
\]
The last inequality uses
\(\log2=\int_1^2dt/t\ge1/2\).
For any positive \(a_{\rm in}\), (12) cannot follow from these
recorded norms. Even an additional cardinality conversion by 81
would give an available support exponent at most \(1/4096<6\).
This explicitly explains why a bound at radius two is not the
next step's complete input at (15).

## 4. A quantitative way to preserve a fermion radius

The radius loss in (15) uses a conservative bound on the actual
conditional mean. The completion of the square in
[majorana_forest_before_compact_integration.md](../../stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md),
equations (3)–(4), is exactly
\[
 \lambda=\xi+\sqrt3\,GQ^\dagger\chi-GC^{-1}F^T\eta.
 \tag{18}
\]
Here \(F\) is the full original source map in that source, not the
clover field of the preceding note. Its covariance attachment bound
at each retained degree is \((2\Lambda)^{1/2}\), and the source
argument requires
\[
 h_{\rm in}\ge
       \sqrt{2\Lambda}
       +\|\sqrt3\,GQ^\dagger\chi-GC^{-1}F^T\eta\|_{\rm row}.
 \tag{19}
\]
The row norm in (19) includes the whole coarse/source coefficient
algebra and the support weights already charged in that theorem.

Suppose that, for the actual covariances and complete mean supports
used by the step, one proves the following two numerical bounds:
\[
 \|\sqrt3\,GQ^\dagger\|_{\rm row}\le\kappa<1,\qquad
 \|GC^{-1}F^T\eta\|_{\rm row}\le h_\eta.
 \tag{20}
\]
The number \(h_\eta\) includes the actual inherited source radii,
not fictitious one-site source replacements. If the retained radius
is \(h\), (19) is then verified at the same fine radius \(h\) by
\[
 \boxed{h\ge
               \frac{\sqrt{2\Lambda}+h_\eta}{1-\kappa}.}
 \tag{21}
\]
Indeed
\(\sqrt{2\Lambda}+\kappa h+h_\eta\le h\) is equivalent
to (21). The source tree proof then uses its same complete
coefficient bound \(h^n\) at all degrees. Its actual forest constants
are recomputed with this \(h\); this is not a rescaling of the
physical Majorana field or its sources.

For a step-dependent sequence, the exact sufficient recurrence is
\[
 h_j\ge\sqrt{2\Lambda_j}
               +\kappa_j h_{j+1}+h_{\eta,j}.
 \tag{22}
\]
A uniform \(\kappa_j\le\kappa<1\), covariance bound
\(\Lambda_j\le\Lambda\), and inherited-source bound
\(h_{\eta,j}\le h_\eta\) give the single positive invariant radius
(21). This is a positive quantitative sufficient condition for the
radius part of C15. The currently proved larger estimate
\(\Lambda(432\sqrt3+1)\) does not prove (20).
An exact constant-mode identity alone also does not control the
absolute weighted row sum in (20).

The rough-field measure can use a different proved rare-budget
estimate if the actual joined theorem supports that allocation.
Equation (21) is not an assertion that a GOOD row bound automatically
holds for every compact rough field or every coefficient derivative.
All covariance, mean and source supports in (20) must be actual.

## 5. Scalar matching is required beyond the free Hessian

The exact scalar mismatch in (5), apart from determinant/Pfaffian
terms, is
\[
 \frac1{g_j^2}\left[
    \frac{g_j^2}{g_{j+1}^2}S_{j+1}^+(\bar U)
                   -\mathcal S_j(U_{*,j};\bar U)\right].
 \tag{23}
\]
Take \(\bar U\) in the next step's actual GOOD evaluation domain.
In this paragraph \(\epsilon_V\) is the proposed norm bound on the
already vacuum-subtracted interaction being tested, with its exact
vacuum factor retained outside it. It is not a bound on an
unsubtracted function from which a vacuum is then removed for free.
After displaying that exact vacuum value, define \(D_j(\bar U)\)
to be the bracket's vacuum-subtracted value **divided by \(V_c\)**:
\[
 D_j(\bar U)=\frac1{V_c}\left[
    \frac{g_j^2}{g_{j+1}^2}
          \bigl(S_{j+1}^+(\bar U)-S_{j+1}^+(\mathbf1)\bigr)
   -\mathcal S_j(U_{*,j}(\bar U);\bar U)
   +\mathcal S_j(U_{*,j}(\mathbf1);\mathbf1)\right].
\]
Suppose the absolute scalar value of all the other retained terms
at this field, with their vacuum constants displayed in the same
way and again **divided by \(V_c\)**, is bounded by \(B_j\).
A rooted GOOD bound \(\epsilon_V\) bounds the total scalar
interaction by \(\epsilon_V V_c\), hence its value per coarse
site by \(\epsilon_V\). Evaluation therefore necessarily gives
\[
 \boxed{|D_j(\bar U)|\le g_j^2(\epsilon_V+B_j).}
 \tag{24}
\]
This is just the reverse triangle inequality applied to the exact
identity (5). It has no asymptotic replacement of the scalar action.
If a proposed reference has
\(|D_j(\bar U)|\ge d>0\) for a given family and \(B_j\le B\), then
admission is impossible whenever
\(g_j^2<d/(\epsilon_V+B)\).
That conditional observation does not assert such a mismatch for the
actual physical reference; its calculation is a separate task.
Matching quadratic coefficients at identity does not bound the
unmatched nonlinear value in (24).

The positive completion theorem gives an exact sufficient compact
sign and cut criterion once the residual twenty-one coefficients
are known. It does not erase (23). In particular the remainder
after the sixty-eight tests contains all unmatched scalar degrees,
including the zero-source part, and they must satisfy the next
GOOD/global envelopes with their actual signs.

## 6. The global envelope and exact normalization

The input theorem requires both a small complete GOOD norm and an
independent complete envelope on the original full compact cycle
and its guarded contour. A local Taylor estimate cannot be used
as a global bound without an additional argument. Already for a
single original plaquette about identity, put
\[
 a_r=e^{6r}-1,\qquad 0<a_r<2.
 \tag{25}
\]
All fine Taylor coefficients of \(1-\operatorname{Tr}U_p/2\) at
component radius \(r\) have sum at most \(a_r\). Hence the
gauge-invariant polynomial
\[
 \epsilon e^{-4a}
          \left(\frac{1-\operatorname{Tr}U_p/2}{a_r}\right)^n
 \tag{26}
\]
has one-support Taylor norm at most \(\epsilon\). At the allowed
compact plaquette \(U_p=-\mathbf1\), its value is exactly
\(\epsilon e^{-4a}(2/a_r)^n\). It is unbounded as \(n\) increases.
This is an explicit fixed-chart nonimplication; it is not claimed
to be a counterexample to the stronger actual stationary/coarse
joint norm. That stronger composition and the independent global
cap must each be proved for (5).

There is also an exact normalization test inherent in a global
finite interaction cap. Suppose, after retaining its explicit
vacuum \(e_{j+1}V_c\), the exact scalar interaction on the full
compact cycle has a rooted absolute bound \(B_{j+1}\). Then its
total scalar value is at most \(B_{j+1}V_c\). Setting the fermions
and sources to zero only to evaluate this coefficient in (6)
implies the necessary two-sided bound
\[
 \boxed{
 e^{-B_{j+1}V_c}
 \le\left|\rho_{j+1}(\bar U,0,0)
        \exp\left(S_{j+1}^+(\bar U)/g_{j+1}^2-e_{j+1}V_c\right)\right|
 \le e^{B_{j+1}V_c}.}
 \tag{27}
\]
In particular, a finite globally defined logarithmic interaction
requires this scalar coefficient not to vanish. Equation (2)
proves a logarithm on its stated analytic domain; it alone is not
a full-compact lower bound (27). No assertion of a physical zero,
a positive physical Pfaffian, or an absolute-to-signed partition
comparison is made here.

The coupling-dependent cap considered in the companion compact
note can enlarge the permissible \(B_{j+1}\); it does not remove
the separate GOOD requirement or the exact normalization in (27).

## 7. Explicit next-input checks

For the source's stated sufficient interacting class, after displaying
the exact vacuum and retaining the positive curvature compensator,
the entire remaining function in (5) must obey
\[
 \begin{split}
 \|\text{remaining }V_{j+1}\|_{{\rm GOOD},\,1024a,\,h_{\rm fine},
                                         \,\rho,\,{\rm all\ sources}}
                                         &\le\epsilon_V/2,\\
 \|\text{remaining }V_{j+1}\|_{{\rm global},\,1024a,\,h_{\rm fine},
                                         \,{\rm all\ sources}}
                                         &\le1 .
 \end{split}
 \tag{28}
\]
These are the source's last sufficient conditions, not new acceptance
criteria. If a more general rigorously extended global cap is used,
its exact cap and remaining rare exponent replace the second line.
The first line and the complete source radii remain independent
requirements.

The calculation has supplied: the exact function (5); the improved
fermionic parameter bounds (9)–(10); the sharp norm transfer
(12)–(17); the invariant-radius sufficient condition (20)–(22);
the unavoidable scalar comparison (24); and the global scalar
normalization test (27). The companion note supplies the full real
twenty-one-channel positive completion, its explicit cut gap and
its fixed-real-background square-root moments.

To close C15 one must still verify these requirements for the actual
output, with complete coarse/source support and its physical
normalization, while keeping every next parameter in its proved
domain. To close C16 one must additionally solve the physical
renormalization conditions along that admitted trajectory.
No score increase follows from the identities and sufficient
conditions alone.
