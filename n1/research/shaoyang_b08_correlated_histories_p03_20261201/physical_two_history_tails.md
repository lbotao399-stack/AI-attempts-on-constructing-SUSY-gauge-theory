# Actual two-history determinant: a logarithmically enhanced inverse tail

Human operator: Guo Shaoyang. Author: ChatGPT, GPT-6 Astra Pro,
independent subagent /root/structural_inverse under P03. No endpoint
numerator is considered. No ledger, regulator, source or owner changes.

## 1. Immutable physical input and new claim

Use original Wilson--Majorana periodic SU(2) links, the complete
antiperiodic temporal adjoint Majorana field, full four-leaf clovers,
both physical spinor traces, and t=N/3. Put

\[
p(U)=\operatorname{Pf}(CD_W(m;U))/\operatorname{Pf}(C),\qquad
W(U)=e^{-\beta A(U)},\qquad
Z=\int pW\,dH>0,\quad Z_{\rm abs}=\int |p|W\,dH.
\]

The charge matrix C extends over all original site/color slots. This
is the original oriented Pfaffian convention; every complete source
polynomial uses the same fixed normalization 1/Pf(C). No square-root
choice or change of physical normalization is made.

Write \(a_i(U)=\widehat c_i(U)\), \(b_i(U)=\widehat\tau_i(U)\)
for the complete original Berezin polynomials before gauge integration.
Use the unchanged independent-history kernel

\[
K(U,V)=a_1(U)b_2(V)-a_2(U)b_1(V),\qquad
\delta=Z^{-2}\int W(U)W(V)K(U,V)\,dH(U)dH(V).
\tag{1}
\]

The source is PR #245 at
6e08bd5efbb9995ed377675402aa3961b269e509, through its byte-pinned
inputs/two_history.md, equations (2)--(4). The physical crossing input is
n1/research/stage45_ordered_physical_ward_20261128/rank_two_helical_ward_overlap.md,
present in input main e071c72aa4c73ff5faa50a160e38365ca1f70cc9
and PR #245; its Git blob is ccea74bcdef7b028967bac053300a21d394986d3.

Sections 1--5 of that physical input construct, at each admitted
sufficiently large fixed regulator and generic negative mass in its
stated regime, a genuine full-link configuration \(U_*\) such that

\[
p(U_*)=0,\qquad dp(U_*)\ne0,\qquad K(U_*,U_*)<0.
\tag{2}
\]

The simple zero is a full Majorana corank-two zero. Its complete
source minor remains nonzero. This physical input is inherited as an
analytic theorem at its stated scope, not inferred from its reduced
floating-point replay. Section 6 already proves one-history \(R^{-2}\)
tails and the diagonal determinant's failure of absolute integrability.
The new result here is the exact *independent two-history* tail,
including its logarithm and normalized coefficient:

\[
\mathbb P_{\rm abs}^{\otimes2}
  (\text{localized } |K/(p\,p')|>R)
  \asymp R^{-2}\log R.
\tag{3}
\]

The determinant subtraction does not cancel this tail because the
complete K, rather than either individual product alone, is nonzero
at (2). This is a counterexample to a finite-second-moment proof route
on the actual full compact measure. It does not say that the
integrated delta vanishes, and it does not obstruct the polynomial
gauge-only covariance identity of #245.

## 2. Exact physical expectation and integrability

The positive total-variation probability of the original physical
signed measure is

\[
d\mu_{\rm abs}(U)=Z_{\rm abs}^{-1}|p(U)|W(U)\,dH(U).
\]

Define \(Y=K/(p(U)p(V))\) off the singular sets. The singular set is
Haar-null: p is a nonzero real-analytic function, since Z>0; the
zero set of a nonzero real-analytic function on the connected
full compact group has Haar measure zero. The physically unbiased
estimator for the actual determinant, sampled from
\(\mu_{\rm abs}^{\otimes2}\), is

\[
X_\delta(U,V)=
 \left(\frac{Z_{\rm abs}}{Z}\right)^2
 \frac{K(U,V)}{|p(U)|\,|p(V)|}.
\tag{4}
\]

Equivalently it is \((Z_{\rm abs}/Z)^2\operatorname{sgn}(p(U)p(V))Y\).
Thus \(\mathbb E_{\rm abs}^{\otimes2}X_\delta=\delta\).
All products in (1) stay two independently integrated histories.

Since K is continuous on the compact full two-history configuration
space, no inverse estimate is needed for the first absolute moment:

\[
\mathbb E_{\rm abs}^{\otimes2}|X_\delta|
=Z^{-2}\int W(U)W(V)|K(U,V)|\,dH(U)dH(V)<\infty.
\tag{5}
\]

The physical current \(c=c_2(N/3)>0\) in #223 is the *integrated* full
current, not a fieldwise normalization. Set
\(X_d=X_\delta/c^2=C_N K/(|p|\,|p'|)\), with

\[
C_N=\left(\frac{Z_{\rm abs}}{Zc}\right)^2.
\tag{6}
\]

Then \(\mathbb E_{\rm abs}^{\otimes2}X_d=\delta/c^2\).
The finite positive constant \(C_N\) cannot be silently omitted.

## 3. Product-pole theorem with the exact coefficient

The regular value theorem gives a smooth chart \(U=\Phi(s,y)\)
near \(U_*\) with \(p(\Phi(s,y))=s\). The complete gauge weight and
Haar Jacobian combine into a smooth strictly positive \(w(s,y)\);
therefore \(W\,dH=w(s,y)\,ds\,dy\) in this chart. Use the same chart
for the second history, with coordinates \(V=\Phi(t,z)\).

Choose a nonnegative smooth compactly supported function f on the
product chart, positive at \((U_*,U_*)\). Shrink its support so that
K is bounded away from zero on a smaller neighborhood where f is
positive. There is no source deletion: f only localizes a lower
bound inside the original full measure. Define

\[
I_f=\frac1{Z_{\rm abs}^2}
 \int f(0,y,0,z)\,w(0,y)w(0,z)
       |K(\Phi(0,y),\Phi(0,z))|^2\,dy\,dz>0.
\tag{7}
\]

Then

\[
\boxed{\lim_{R\to\infty}\frac{R^2}{\log R}
 \mathbb E_{\rm abs}^{\otimes2}
     [f\,\mathbf 1_{\{|Y|>R\}}]=2I_f.}
\tag{8}
\]

The two physically normalized versions are

\[
\lim_{R\to\infty}\frac{R^2}{\log R}
 \mathbb E_{\rm abs}^{\otimes2}
 [f\,\mathbf 1_{\{|X_\delta|>R\}}]
 =2\left(\frac{Z_{\rm abs}}Z\right)^4 I_f,
\tag{9}
\]

\[
\lim_{R\to\infty}\frac{R^2}{\log R}
 \mathbb E_{\rm abs}^{\otimes2}
 [f\,\mathbf 1_{\{|X_d|>R\}}]
 =2C_N^2 I_f.
\tag{10}
\]

Absolute values make (8)--(10) valid if a Clifford frame leaves
complex polynomial coefficients. One never replaces a physical
complex polynomial by a product of separately taken real parts.

### Proof

For positive a,b,k and \(R>k/(ab)\), direct integration gives

\[
\begin{aligned}
&\int_{-a}^a\int_{-b}^b |st|\,
 \mathbf1_{\{|st|<k/R\}}\,dt\,ds\\
&\quad=4\left[
 \int_0^{k/(Rb)}s\frac{b^2}{2}\,ds
 +\int_{k/(Rb)}^a s\frac{k^2}{2R^2s^2}\,ds
 \right]\\
&\quad=\frac{k^2}{R^2}
 \left[1+2\log\left(\frac{abR}{k}\right)\right].
\end{aligned}
\tag{11}
\]

Fix y,z temporarily. Away from a small square
\(|s|,|t|<\eta\), the boundedness of K and f,w makes the tail integral
\(O_\eta(R^{-2})\): for example \(|s|\ge\eta\) forces
\(|t|\le M/(R|s|)\), and integrating \(|st|\) gives a bounded
multiple of \(R^{-2}\int_\eta^a ds/s\). Such terms vanish after
multiplication by \(R^2/\log R\).

Inside that square, uniform continuity makes K and the density
factor arbitrarily close to their values at s=t=0. Sandwich the
event by constant thresholds \((|K(0,0)|\pm\epsilon)/R\) and the
density by its value plus or minus \(\epsilon\), with a nonnegative
lower bound. Equation (11), followed by \(\epsilon\downarrow0\),
gives \(2 f(0,y,0,z)w(0,y)w(0,z)|K(0,y,0,z)|^2\).
A uniform bounded-K version of (11) dominates the scaled tail for
all y,z in the compact support. Dominated convergence proves (8).
Replacing R by a fixed positive multiple of R proves (9)--(10),
since \(\log(R/a)/\log R\to1\).

This argument is local at a real, regular zero of the *actual*
oriented Pfaffian. It uses no independent-plaquette replacement
and no finite-dimensional surrogate in place of the original link
space. Both histories each contain all original links.

## 4. Sharp local moment threshold and covariance consequence

For every fixed \(0<q<2\),

\[
\mathbb E_{\rm abs}^{\otimes2}[f|Y|^q]<\infty,
\]

because K is bounded and each singular coordinate gives the locally
integrable factor \(|s|^{1-q}\). For every \(q\ge2\),

\[
\mathbb E_{\rm abs}^{\otimes2}[f|Y|^q]=\infty,
\tag{12}
\]

because f is positive and K is nonzero on a small product box at the
crossing. The same statements hold for \(X_\delta\) and \(X_d\).
The threshold 2 is **local to these regular crossing charts**;
other singular strata are not excluded by this result, so it is
not a claim of global q-moment finiteness for all q<2.

In particular, no constant centering repairs the second moment:
for any finite complex a,
\(\mathbb E_{\rm abs}^{\otimes2}|X_\delta-a|^2=\infty\).
On the localized chart,

\[
\mathbb E[f|X_d|^2\mathbf1_{\{|X_d|\le R\}}]
 =2C_N^2 I_f(\log R)^2+o((\log R)^2).
\tag{13}
\]

This follows from (10) and the exact truncated layer-cake identity.
The contribution from a bounded initial range is negligible, and
\(R^2\mathbb E[f\mathbf1_{\{|X_d|>R\}}]=O(\log R)\).

The total variation of the signed two-history physical measure is
\((Z_{\rm abs}/Z)^2\mu_{\rm abs}^{\otimes2}\), so the corresponding
absolute second-moment obstruction also holds for physical signed
integration of Y. A principal value is not a covariance or an L2 bound.

Equation (12) rules out a variance/Cauchy--Schwarz argument that
first divides source minors by the fieldwise Pfaffian and then
uses the physical sea as a positive probability. It also rules
out treating the full determinant subtraction as a cancellation
of these double poles. The gauge-only q construction of #245
retains polynomial numerators and has finite moments at each
finite regulator; it remains a valid, distinct route.

## 5. The same #223 tuning window is nonempty here

At \(K_0=1\), keep exactly
\(\beta_N=4\log N\), \(t=N/3\), and the #223 forest window

\[
J_N=\left[
 \max\left(-\frac1{2592},-\frac3{25\log N}\right),
 \frac1{2592}\right].
\tag{14}
\]

For \(N\ge1296\), the auxiliary mass interval

\[
J_N'=\left[-\frac1{2N},-\frac1{4N}\right]\subset J_N
\tag{15}
\]

has positive length. The cap inclusion is \(1/(2N)\le1/2592\).
The forest inclusion is \(25\log N\le6N\), valid on this range.
Writing \(m=-u\), every sequence in (15) has
\(u\to0\) and \(N^{-2}/u\le4/N\to0\), exactly the helical source
regime. At each N, remove the source's finite exceptional mass set
needed for invertibility of the full complementary modes.
The remaining masses are nonempty. The analytic crossing theorem
then applies for sufficiently large compatible N in its inherited
scope; 1296 is only the elementary *window inclusion* threshold,
not a new numerical onset of that theorem.

Equivalently, almost every fixed \(\alpha\in[1/4,1/2]\) avoids
the countable union of exceptional masses along \(m_N=-\alpha/N\).
This is an existence statement, not a certificate for any named
numerical alpha and not the construction of a tuned mass.
The source also allows negative masses with \(u\) of order \(1/\log N\)
within its regime and the forest cap, outside its exceptions;
no such extension is needed for the proof above.

The density in each chart is strictly positive at every finite
\(\beta_N\). Its coefficient \(I_f\) can be arbitrarily small as
N grows, and this note supplies no cutoff-uniform lower bound
for it. Small positive chart weight still gives an infinite
second moment at every fixed admitted N.

## 6. Relation to the actual -5/2 truncation error

The #223 estimate is a deterministic error bound for the original
integrated, current-normalized two-history determinant,

\[
\limsup_N \frac{\log\epsilon_N}{N\log N}\le-\frac52.
\]

It is not a background-resolvent variance estimate. The new
product-pole theorem does not estimate the corrected retained
mean and therefore does not beat, contradict or replace this
cutoff error. It establishes that an attempted finite-variance
inverse-Pfaffian route cannot supply the required covariance
margin on the same admissible mass window. The two missing
quantities remain the actual shared-exterior polynomial covariance
correction and a same-mass corrected retained determinant margin.

## 7. Exact CPU check and negative controls

The companion script proves the universal chart integrals by exact
SymPy integration and limits. It checks the product tail's factor
2, the sharp local moment threshold, the squared-log truncated
second moment, and the normalization scaling. It includes:

1. \(K=st\): both poles cancel, the estimator is one and has no
   tail. This detects a missing check of K on the zero surface.
2. Shared diagonal \(U=V\): \(K=-1\) gives a one-variable double
   pole and an exact \(R^{-1}\) tail, unlike (8).
3. Independent product with \(K=-1\): the entire determinant-like
   scalar remains nonzero on the double crossing, yielding
   \((1+2\log R)/R^2\), finite first moment and divergent second.

These finite chart checks verify the analytic integration used
above; they do not compute the interacting N=36 integral or
independently reproduce the inherited physical crossing theorem.
