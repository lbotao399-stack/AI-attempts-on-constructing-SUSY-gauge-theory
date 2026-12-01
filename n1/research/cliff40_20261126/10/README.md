# Marked connected responses of the actual conditional law

26 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent `/root/cumulant144`.
Task: [#144][issue], `cliff40-10`, Wilson–Majorana, frozen gate C15.
Input main: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
Output scope: `n1/research/cliff40_20261126/10/`.

## Result and remaining physical input

This note proves a quantitative marked-activity theorem. It gives a
coefficientwise connected-support bound for arbitrary joint insertions,
an exact all-order affine response bound, and an explicit local stability
estimate under a change of the body activities. The proof preserves every
nonlinear mixed insertion in an activity. It applies to the actual
conditional law when its **source-stable chart identity**, stated in
Section 2, is supplied.

The new estimate is stronger than the unmarked W5 bound
`gamma/(1-q)`: it controls the **difference** between two logarithms by
the local size of the activity difference. With the numerical allocation
in Section 4 that constant is exactly `8/3`. It also gives the mixed
response constant at every occurrence order without a volume factor.

The actual source-stable chart identity and its complete marked Hit prices
are not proved in this packet. In particular, the pure-gauge representation,
the existing zero-source body representation, and the existence of a
local Pfaffian oscillation bound do not establish that input. Issue #144
therefore remains open at its physical scope. There is no new Lean proof,
milestone completion, or score change.

## 1. Inherited notation and immutable inputs

All physical objects and normalizations are those of the pinned W5 and
conditional-measure notes. The following table identifies the symbols
used below; it introduces no alternate normalization.

| Symbols | Meaning in the pinned source |
|---|---|
| `nu_V`, `K^g`, `rho_k`, `f_k`, `rho_(k-1)` | Actual normalized conditional law, gauge kernel, incoming density, full fermion body, and its actual normalizer; conditional-measure equation (1). |
| `F`, `F_0,...,F_p`, `cum^tag` | Complete even observable(s) and the same-law tagged cumulant; conditional-measure equations (4)–(5). |
| `w_i`, `b_i`, `X_i`, `o_i`, `R` | Actual activity, its nonnegative complete price, support, anchor, and unchanged conflict relation; W5 Sections 2–4. |
| `Gas`, `Log`, `coefficient(R,z)` | Original compatible gas, signed connected series, and signed graph coefficient; W5 equations (18)–(19). |
| `h`, `rho`, `I,A,alpha`, `chi,eta,J` | Original complete field/source weights, coefficient indices, retained Majorana generators, odd source tags, and commuting source tags; W5 equation (2). |
| `a`, `gamma`, `delta`, `q`, `epsilon`, `epsilon'` | Outgoing support exponent, Hit budget, tree reserve, geometric ratio, and separately paid positive support reserves; W5 Sections 3–4 and 6. |
| `B`, `coverNumber`, `power`, `order`, `threshold`, `leftDerivs`, `dirBound` | Literal October geometry and derivative budget fields; W5 equations (4)–(5), (8)–(15). |
| `t`, `z`, `alpha` | The existing auxiliary activity parameter, ordered chart parameters, and nonnegative Taylor multi-index. Independently labelled copies of these parameters only extract coefficients; they do not change a physical source or its radius. |

When an activity or its price carries a Taylor index, that index records
its actual coefficient. For example, `w_(i,alpha)` is the coefficient of
`t^alpha` in the same activity `w_i(t)`. The indexed budgets `gamma_alpha`
bound the corresponding coefficient family in the original Hit norm.
Coefficient extraction is written `[t^alpha]`. All comparisons between
power series below compare their **nonnegative coefficients separately**.

The imported analytic source is
[complete_grassmann_cluster_bounds.md][w5] at
`8014eea95b68db9e201be6f1b2e8929e86e68a15`, in particular equations
(3), (6), (12), (14)–(15), (17), (20)–(29), and (35)–(41).
The exact posterior response source is
[normalized_conditional_gauge_derivatives.md][response] at
`a901387556ac578738baa8c5e0c5360bcc865656`, equations (1), (4)–(13).
PR133 final head `0290589cb1796d09eb2cd8309ca5f2d3a9862f63` changes
only metadata and publication review relative to that scientific pin.

## 2. The concrete marked chart input

Keep the actual law

\[
\nu_V(dU)=
\frac{K^{\rm g}(U,V)\rho_k(U)f_k(U)}{\rho_{k-1}(V)}\,dU.
\tag{1}
\]

The tagged lift is exactly conditional-measure equation (4), with the
original likelihood, prediction, Gaussian warning construction, tags,
Haar factors, physical Pfaffian, interaction expectation and denominator.
Every statement about this law requires its original positive finite body
and complete integrability hypotheses.

For any finite family of the requested complete even insertions, require
the following identity in a common neighbourhood of the parameter origin:

\[
\mathbb E^{\rm tag}_{\nu_V}
 \exp\!\left(\sum_{j=0}^p t_jF_j\right)
=\frac{\operatorname{Gas}(R,w(V,t))}
       {\operatorname{Gas}(R,w(V,0))}.
\tag{2}
\]

The physical source radii remain exactly `h,rho`. Equation (2) is a
source-stable identity for the actual integrand, not a definition of the
left side by the right side. Each scalar or tensor coefficient is integrated
with its original gauge transport. The whole even polynomial can be gauge
invariant while individual coefficients are gauge covariant; restricting a
scalar theorem to gauge-invariant coefficients would not prove (2).

The required chart data are:

1. The original conflict relation is symmetric and reflexive, and conflict
   implies overlap of the supplied supports. No conflict is added to force
   a desired factorization.
2. Each supplied activity label has one fixed nonempty complete support `X_i`,
   independent of its Taylor index and the parameter values. This same
   support records all actual fine/coarse gauge dependence, physical
   source support, eligibility flags and tagged prediction footprints
   of every nonzero coefficient of that label. If a coefficient carries
   the insertion `F_j`, `X_i` contains that insertion's complete support.
   Nonlinear coefficients carrying several insertions remain present.
   A decomposition with Taylor-index-dependent supports requires a new
   exact compatible-gas identity with its correct conflict relation;
   splitting coefficients into labels does not automatically preserve it.
3. With complete coefficient prices, or with the original local ordered
   jet prices where needed,

   \[
   \sup_x\sum_{i:x\in X_i}
      b_{i,\alpha}
      e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}
   \le\gamma_\alpha,\qquad
   |w_{i,\alpha}|_{h,\rho}\le b_{i,\alpha}.
   \tag{3}
   \]

   The original coefficient sum remains outside the Healthy supremum.
   For normal convergence, choose positive parameter radii for which

   \[
   \frac{4(2B+1)^4}{\delta}
          \sum_\alpha\gamma_\alpha |t|^\alpha<1.
   \tag{4}
   \]

4. If hard sectors are represented through forced restoration, the exact
   signed restoration identity is part of (2), and its prices are paid
   as in Section 7 below. Finite coefficient bounds do not differentiate
   hard flags. Regular activities retain their common analytic germs.

The following theorem proves connected responses **from these local
activity inputs**. Its hypotheses are not bounds on the desired posterior
cumulants. They still require actual physical work on the chart.

## 3. Coefficientwise tree proof and connected cumulants

For every fixed connected occurrence tuple, expand each activity in its
actual Taylor series. Exterior multiplication retains all original signs;
the complete even norm satisfies W5 equation (3). Thus the absolute value
of a Taylor coefficient of a product is bounded by the coefficient of
the product of the nonnegative price series:

\[
\left|[t^\alpha]\prod_v w_{z(v)}(t)\right|_{h,\rho}
\le
[t^\alpha]\prod_v
       \left(\sum_\beta b_{z(v),\beta}t^\beta\right).
\tag{5}
\]

This is convolution of **all** Taylor coefficients. A coefficient from
one activity can carry several marked insertions at once.

Take the graph signs before the norm. The same signed coefficient
multiplies the full activity product. The pinned October tree bound gives

\[
|\operatorname{coefficient}(R,z)|
\le \#\{\hbox{admissible rooted trees on the occurrences}\}.
\tag{6}
\]

For a parent support `Y`, equation (3) gives, coefficient by coefficient,

\[
\begin{aligned}
&\sum_{i:X_i\cap Y\ne\varnothing}
 \sum_\alpha b_{i,\alpha}t^\alpha
 e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}\\
&\le |Y|\sum_\alpha\gamma_\alpha t^\alpha\\
&\le (2B+1)^4\operatorname{coverNumber}(B,Y)
                     \sum_\alpha\gamma_\alpha t^\alpha.
\end{aligned}
\tag{7}
\]

All coefficients in (7) are nonnegative. Multiplication, addition and
the successive leaf sums in the tree proof preserve coefficientwise
inequalities. The original payment for `k` children is

\[
\max\{\delta\operatorname{coverNumber}(B,Y),1\}^{k}
\le k!e^{\delta\operatorname{coverNumber}(B,Y)}.
\tag{8}
\]

The original sum of child factorials is

\[
\sum_{\mathrm{parent\ maps}}\prod_v(\#\mathrm{children}(v))!
=j!\binom{2j}{j}\le j!4^j.
\tag{9}
\]

Root a cluster at one of its `j+1` occurrences whose support hits `x`.
The overcount by `j+1` cancels that factor in `(j+1)!`. Equations
(5)–(9) and the subadditivity of the original cover number now give,
**before summing Taylor coefficients**,

\[
\begin{aligned}
&\frac1{(j+1)!}
\sum_{\substack{z\\x\in Y=\bigcup_v X_{z(v)}}}
 e^{a\operatorname{coverNumber}(B,Y)}
 \left|[t^\alpha]
      \operatorname{coefficient}(R,z)\prod_vw_{z(v)}(t)
 \right|_{h,\rho}\\
&\le[t^\alpha]
 \left(\frac{4(2B+1)^4}{\delta}\right)^j
 \left(\sum_\beta\gamma_\beta t^\beta\right)^{j+1}.
\end{aligned}
\tag{10}
\]

In particular, this argument does **not** differentiate an inequality
between numerical values. It establishes nonnegative coefficient
domination through every tree sum. Summing `j` under (4) proves

\[
\boxed{
\begin{aligned}
&\sum_{j\ge0}\frac1{(j+1)!}
\sum_{\substack{z\\x\in Y}}
 e^{a\operatorname{coverNumber}(B,Y)}
 \left|[t^\alpha]
      \operatorname{coefficient}(R,z)\prod_vw_{z(v)}(t)
 \right|_{h,\rho}\\
&\le[t^\alpha]\,
\frac{\sum_\beta\gamma_\beta t^\beta}
 {1-\dfrac{4(2B+1)^4}{\delta}
                       \sum_\beta\gamma_\beta t^\beta}.
\end{aligned}}
\tag{11}
\]

The proof first uses finite alphabets and finite Taylor truncations.
The right side is independent of both truncations and of the lattice
volume. Monotone limits of the nonnegative majorants give absolute local
summability for the countable complete coefficient family. The stipulated
common germs and the locally uniform majorant give the derivative
identification on smaller neighbourhoods. A merely bounded jet on a
closed Healthy set would not suffice.

By the original gas/log identity, (2) has exact logarithm

\[
\log\mathbb E^{\rm tag}_{\nu_V}
       e^{\sum_jt_jF_j}
=\operatorname{Log}(R,w(V,t))-
  \operatorname{Log}(R,w(V,0)).
\tag{12}
\]

Every nonconstant Taylor coefficient on the right is unchanged by the
second term. Expanding the scalar logarithm and differentiating once
in each labelled parameter gives exactly

\[
\begin{aligned}
\operatorname{cum}^{\rm tag}_{\nu_V}(F_0,\ldots,F_p)
&=[t_0\cdots t_p]\log
                 \mathbb E^{\rm tag}_{\nu_V}e^{\sum_jt_jF_j}\\
&=\sum_{\pi\vdash\{0,\ldots,p\}}
(-1)^{|\pi|-1}(|\pi|-1)!
\prod_{A\in\pi}\mathbb E^{\rm tag}_{\nu_V}\prod_{j\in A}F_j.
\end{aligned}
\tag{13}
\]

Every contributing cluster contains every insertion support. Choose
`x` in any nonempty root insertion support. Equation (11) therefore
gives a connected-support bound for the actual cumulant, without a
factor equal to the volume. If the input exponent contains a separately
paid `epsilon'`, the bound at outgoing exponent `a` has the additional
factor

\[
e^{-\epsilon'\operatorname{coverNumber}
                   (B,\bigcup_{j=0}^p\operatorname{supp}F_j)}.
\tag{14}
\]

This follows term by term because every cluster support contains that
union. For repeated insertions extracted as `[t^n]`, the derivative is
exactly `n![t^n]`; for distinct labelled insertions in (13) it is the
displayed coefficient, with no extra factorial. Original exterior source
derivatives retain their exterior signs and original commuting-source
derivatives retain their original multi-index factorials.

For a single parameter at radius `|t|=r>0`, equation (11) also gives the
all-order bound

\[
\sum_{\mathrm{rooted\ clusters}}
 e^{a\operatorname{coverNumber}(B,Y)}
 \left|\left.\frac{d^n}{dt^n}
                  \operatorname{term}(R,w(t))\right|_{t=0}
 \right|_{h,\rho}
\le
\frac{n!}{r^n}
\frac{\sum_{j\ge0}\gamma_j r^j}
 {1-\dfrac{4(2B+1)^4}{\delta}\sum_{j\ge0}\gamma_j r^j}.
\tag{15}
\]

This controls every source occurrence order when its stated complete
local analytic price holds. It is not an assertion of a volume-uniform
complex tube for arbitrary globally growing coarse gauge directions.

## 4. Explicit mixed response and local reweight stability

Consider first the affine activity change

\[
w_i(t)=w_{i,0}+\sum_{j=1}^{r}t_jw_{i,j},
\quad
\sup_x\sum_{i:x\in X_i}b_{i,j}
e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}\le\gamma_j.
\tag{16}
\]

Here `q=4(2B+1)^4 gamma_0/delta<1`. Expanding the denominator in (11)
at its constant coefficient gives

\[
\begin{aligned}
&\frac{\gamma_0+\sum_{j=1}^{r}t_j\gamma_j}
 {1-\dfrac{4(2B+1)^4}{\delta}
                         (\gamma_0+\sum_{j=1}^{r}t_j\gamma_j)}\\
&=\frac{\gamma_0}{1-q}
 +\sum_{n=1}^{\infty}
  \frac{\bigl[4(2B+1)^4/\delta\bigr]^{n-1}}
       {(1-q)^{n+1}}
             \left(\sum_{j=1}^{r}t_j\gamma_j\right)^n.
\end{aligned}
\tag{17}
\]

Only `n=r` contributes `t_1...t_r`. Its multinomial coefficient is
`r!`, so the exact mixed response majorant is

\[
\boxed{
\frac{r!\,[4(2B+1)^4/\delta]^{r-1}}
     {(1-q)^{r+1}}\prod_{j=1}^{r}\gamma_j,
\qquad r\ge1.}
\tag{18}
\]

This is a Fréchet response of the connected activity logarithm. It is a
physical cumulant only when the actual marked chart has the stated
affine form. Actual coarse-noise insertions generally have nonlinear
mixed coefficients; their bound is (11), not the affine specialization.

For one activity difference, expand
`Log(R,w_0+w_1)-Log(R,w_0)` coefficient by coefficient in its bookkeeping
parameter and retain every positive order. Equation (17) yields

\[
\begin{aligned}
&\sum_{\mathrm{clusters\ hitting}\ x}
 e^{a\operatorname{coverNumber}(B,Y)}
 |\operatorname{term}(R,w_0+w_1)
       -\operatorname{term}(R,w_0)|_{h,\rho}\\
&\le\sum_{n=1}^{\infty}
 \frac{[4(2B+1)^4/\delta]^{n-1}\gamma_1^n}
      {(1-q)^{n+1}}\\
&=\frac{\gamma_1}
 {(1-q)\,[1-q-4(2B+1)^4\gamma_1/\delta]}.
\end{aligned}
\tag{19}
\]

The sums compare terms with the same original alphabet and supports.
If labels are split, use their actual common refinement and preserve
the original compatible-gas identity; assigning artificial conflicts
would change the integral.

An explicit sufficient allocation is

\[
\gamma_0\le\frac{\delta}{16(2B+1)^4},\qquad
\gamma_1\le\frac{\delta}{16(2B+1)^4}.
\tag{20}
\]

The unmarked ratio is at most `1/4`, the deformed ratio at most `1/2`,
and (19) is bounded by

\[
\frac{\gamma_1}{(3/4)(1/2)}=\frac83\gamma_1.
\tag{21}
\]

Body normalization removes the single joint constant coefficient from
each logarithm. That projection is contractive in the original complete
norm, so (19)–(21) apply to the full normalized source logarithm too.
They do not require the extensive partition function to be close to one.
To meet a specified outgoing local tolerance `epsilon`, the explicit
sufficient additional test is `gamma_1 <= 3 epsilon/8`, together with
(20) and every separately required support reserve.

## 5. Actual ordered gauge scores and their mixed contacts

For the literal ordered chart from the posterior-response source,

\[
V_b(z)=e^{z_m\operatorname{colorMat}(A_{m,b})}
              \cdots e^{z_1\operatorname{colorMat}(A_{1,b})}V_b,
\tag{22}
\]

the exact factor multiplying the tagged base integrand is

\[
\frac{S.\operatorname{noise}_\beta
          (S.\operatorname{prediction}(U,t),V(z))}
     {S.\operatorname{noise}_\beta
          (S.\operatorname{prediction}(U,t),V)}
=\exp\!\left[
\frac{\beta S.\operatorname{kernel.penalty}}2
\sum_b\operatorname{tr}\!\left((V_b(z)-V_b)
              S.\operatorname{prediction}(U,t)_b^{-1}\right)\right].
\tag{23}
\]

In (23), `t` inside `prediction(U,t)` is the original discrete tag, as
in the pinned source; it is not an auxiliary scalar parameter. The trace
has its holomorphic continuation when the chart variables are complex.
The coarse field is real at their origin.

To get the actual deformed conditional expectation, divide the base
expectation containing (23) and the observable by the base expectation
of (23) alone. The denominator is exactly
`rho_(k-1)(V(z))/rho_(k-1)(V)`. Applying a source-stable chart identity
to these two explicit integrands gives precisely the two-gas difference
in (12). Fine-field flags and likelihoods have not been differentiated.

For the mixed derivative with index block `i_1<...<i_s`, the logarithm
of (23) contributes

\[
\frac{\beta S.\operatorname{kernel.penalty}}2
\sum_b\operatorname{Re}\operatorname{tr}\!\left[
 \operatorname{colorMat}(A_{i_s,b})\cdots
 \operatorname{colorMat}(A_{i_1,b})V_b
 S.\operatorname{prediction}(U,t)_b^{-1}\right].
\tag{24}
\]

The factors retain this order. A single activity may carry any nonempty
subset of these derivatives. The exact normalized response consequently
is the inherited formula

\[
\mathrm{leftDerivs}(\mathbb E^{\rm tag}_{\nu_\cdot}F,\ell,V)
=\sum_{I\subseteq\{1,\ldots,m\}}
  \sum_{\pi\vdash I^c}
  \operatorname{cum}^{\rm tag}_{\nu_V}\!\left(
  \mathrm{leftDerivs}(F,\ell|_I,V),
  \bigl(\mathrm{leftDerivs}(\log\mathrm{noise},\ell|_A,V)
                                                \bigr)_{A\in\pi}\right).
\tag{25}
\]

The zero-score term is the expectation of the sole argument. The first
two orders, for a coarse-field-independent `F`, are explicitly

\[
\begin{aligned}
D_{A_1}\mathbb E F
 &=\mathbb E(FD_{A_1}\log\mathrm{noise})
   -\mathbb EF\,\mathbb E D_{A_1}\log\mathrm{noise},\\
D_{A_1}D_{A_2}\mathbb E F
 &=\operatorname{cum}(F,D_{A_1}D_{A_2}\log\mathrm{noise})
   +\operatorname{cum}(F,D_{A_1}\log\mathrm{noise},
                            D_{A_2}\log\mathrm{noise}).
\end{aligned}
\tag{26}
\]

All expectations and cumulants in (26) are under the same actual tagged
law. Equation (11) controls the mixed activity coefficients underlying
both terms of the second line, if (3) has been verified for (23). A bound
on the first-order score alone omits the first term of that line.

## 6. Original polynomial directions and the separate reserves

There are two equivalent useful input organizations. The first supplies
the activity prices directly in the original local jet norm W5 (4).
The second supplies complete single-bond marked derivative coefficients,
sums all their assigned bond labels in (3), and attaches their polynomial
direction weights only after the connected cluster is formed. The
following computation gives the latter conversion.

Include the origin of every differentiated coarse bond in the complete
cluster support `Y`. For a root `x in Y`, every direction obeys the
original bound and the cover geometry gives

\[
\begin{aligned}
\prod_{i=1}^{m}\|A_{i,b_i}\|
&\le\mathrm{threshold}^{m}
       \prod_{i=1}^{m}(1+\mathrm{sep}(b_i.1,x))^{\mathrm{power}}\\
&\le\mathrm{threshold}^{m}
       [(2B+1)^4\operatorname{coverNumber}(B,Y)]^{
                                      \mathrm{power}\,m}\\
&\le\mathrm{threshold}^{m}(2B+1)^{4\mathrm{power}\,m}
 \frac{(\mathrm{power}\,m)!}{\epsilon^{\mathrm{power}\,m}}
 e^{\epsilon\operatorname{coverNumber}(B,Y)}.
\end{aligned}
\tag{27}
\]

The last line is the indicated single term of the exponential series.
Thus apply (11) at exponent `a+epsilon`, then multiply its right side
by the explicit prefactor in the last line of (27). The sum over bond
assignments was already included in the local marked Hit input; there
is no global factor `sum_b ||A_b||` and no unsummed direction tail.
This step only applies when the support really contains those bond
origins and the actual prediction read footprints.

For the original jet norm sum the resulting bounds for
`0 <= m <= order` with their original factors `1/m!`. This pays all
polynomial directions at each prescribed finite order. The factorial
`(power*m)!` is displayed explicitly. It is not replaced by an assumed
analytic `m!` bound uniform over globally growing directions.

If activities were priced at their own anchors instead, W5 (11)–(12)
give the same anchor factor at total derivative order `m`; one must not
apply (27) a second time to the same derivatives. Either organization
requires its own support reserve `epsilon` in addition to the tree
reserve `delta`.

When only an origin sum is known, conversion to Hit requires a further
independent positive reserve `epsilon'`. The multiplier is exactly

\[
\sum_{d=0}^{\infty}(2d+1)^4
 e^{-\epsilon'(d+1)/(2B+1)^4}
=\frac{e^{-\epsilon'/(2B+1)^4}
 (1+76e^{-\epsilon'/(2B+1)^4}
    +230e^{-2\epsilon'/(2B+1)^4}
    +76e^{-3\epsilon'/(2B+1)^4}
    +e^{-4\epsilon'/(2B+1)^4})}
 {(1-e^{-\epsilon'/(2B+1)^4})^5}.
\tag{28}
\]

Every `gamma_alpha` in (3), (4) and (20) must be multiplied by this
factor if this conversion is needed. Reserve used in (28) cannot also
pay the optional extra decay (14). If that decay is required, allocate
another positive reserve in the input support exponent.

The marked theorem retains the non-small near/reference term explicitly.
Only the actual difference or far family whose complete Hit price obeys
(20) can enter (19). A non-small quadratic reference or its source
contact cannot be put into a small activity budget by omitting it.

## 7. Forced restoration, application test, and the first open estimate

The result does not turn warning probabilities into posterior
probabilities. For a restored family, keep the original fixed common
Gaussian warning law, joint catastrophe estimates, actual hard flags
and every positive copy multiplicity. W5 (35) gives the precise second
tree condition

\[
\frac{t e^\mu c}{1-\sigma}
+\frac{t\gamma}{(1-\sigma)(1-q)}\le\eta\le\sigma,
\qquad
\frac{4(2B+1)^4\eta}{\delta'}\le q'<1.
\tag{29}
\]

Use (29) with the complete **marked** prices at the chosen radii and
after every required anchor/origin conversion. Its full copy tail is
`t^(-m) exp(-mu) eta/(1-q')`. The reserve `delta'` is additional to
the unforced `delta`. Taking `t=2`, `sigma=1/2` recovers the source's
payment `4 pledgeX + 8 pledgeA <= 10(pledgeA+pledgeX)`. The present
theorem grants no new budget to replace the marked hypotheses of (29).

To use this packet on the first actual quadratic output, the first
unproved test is now concrete:

1. In the literal October chart expansion, insert the full W2 Schur
   expression and both original mixed/contact source coefficients.
   At ratio three these are `3-3 Q M^(-1) Q^T`,
   `sqrt(3) M^(-1) Q^T`, and `M^(-1) C^(-1)`, with the original
   quadratic signs from conditional-measure equations (23)–(24).
   At general admitted odd `L`, use the pinned direct-`L` expression.
2. Multiply that exact tagged chart integrand by (23). Identify every
   Taylor coefficient of the resulting activity, including coefficients
   where several score marks meet one activity. Prove that its support
   contains the actual source legs, differentiated bond origins, and
   tagged prediction footprints. This is the source-stability extension
   that zero-source Rep does not supply.
3. Prove the complete local marked coefficient prices (3) at a nonzero
   radius, including the actual interacting Pfaffian body, coefficientwise
   Healthy supremum, original source radii and the same denominator.
   Check (20), or the general criterion (4), after the explicit costs
   (27)–(29). For the first-order covariance, already the one-Schur/one-score
   mixed activity family is a decisive concrete supplier.
4. Retain the near reference and its source factors outside the small
   difference, prove the exact forced restoration, and then use
   (11)–(15), (19), (25) to obtain the actual connected responses.

This is an explicit handoff to #143, #142 and the source transport work.
Neither the pure-gauge scalar chart alone nor the bare fermion open-word
expansion alone proves step 2 or step 3. The full interacting trajectory,
changing calendar, tuned mass, terminal normalization and physical
supersymmetry restoration remain separate.

## 8. Verification scope

`verify_marked_responses.py` uses exact rational arithmetic. It compares
finite normalized generating coefficients with the partition-sum
cumulants, checks repeated-label connected logarithms and nonlinear
mixed activity contacts, and verifies the response constants and strict
reserve allocation. Negative controls omit the denominator and the
mixed contact. The certificate records what each finite check establishes.

The coefficientwise tree proof above establishes the conditional
all-order result. Finite replay does not establish the actual chart
input, cutoff uniformity, or a formal Lean theorem. A separately
attributed reviewer must assess this distinction and the proof.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/144
[w5]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md
[response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md
