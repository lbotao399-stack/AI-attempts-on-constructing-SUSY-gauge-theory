# A massive vacuum bound for massless insertions

Fix regular two-link fields. Write $D$ for the overlap, $C$ for charge
conjugation on its components, $D_m=m I+(1-m)D$ and
$V_m=\operatorname{Pf}(CD_m)/\operatorname{Pf}(C)$, with $0<m\le1$.

## Ordered gluino words

For every list of $h$ indices, including repetitions,

$$
(\sqrt m)^h\left|
\frac{\int d\lambda\,\exp(\lambda^TCD\lambda/2)\lambda_{i_1}\cdots\lambda_{i_h}}
     {\int d\lambda\,\exp(\lambda^TC\lambda/2)}
\right|\le V_m .
$$

[MinorSource](MinorSource.lean) evaluates the top component of a pair
wave acted on by pure creators. Repeated indices give zero. Otherwise
each creator deletes one index in the top row of the matrix element,
with a sign of modulus one. The result in absolute value is the modulus
of the Pfaffian on the complement $s$ of the inserted indices.
[MinorReading](MinorReading.lean) proves the reference integral has
modulus one. The signed identity retains its phase.

Put $X=D^\dagger D$. The unitary polar factor gives

$$
I-X=(I-D)^\dagger(I-D),\quad
0\le X\le I,\quad D_m^\dagger D_m=m^2 I+(1-m^2)X .
$$

The Pfaffian square identity, the squared column norm on the exterior
algebra and the unitarity of charge conjugation give

$$
|\operatorname{Pf}((CD)_{ss})|^4
=|\operatorname{quant}(CD)_{ss}|^2\le\operatorname{quant}(X)_{ss}.
$$

For $X=U\operatorname{diag}(x_i)U^\dagger$, the last expression is

$$
\sum_{|t|=|s|}|\operatorname{quant}(U)_{st}|^2\prod_{i\in t}x_i,
\qquad \sum_{|t|=|s|}|\operatorname{quant}(U)_{st}|^2=1 .
$$

Every $y_i=m^2+(1-m^2)x_i$ bounds both $x_i$ and $m^2$ from above.
Since $h$ indices are omitted,

$$
m^{2h}\prod_{i\in t}x_i
\le\prod_{i\in t}y_i\prod_{i\notin t}y_i
=\det(D_m^\dagger D_m)=V_m^4 .
$$

Take fourth roots and use Step 03. The argument includes singular
backgrounds. See [MinorOverlap](MinorOverlap.lean),
[MinorDiagonal](MinorDiagonal.lean), [MinorGrade](MinorGrade.lean)
and [MinorMass](MinorMass.lean).

## Physical columns

Use the same finite gauge measure on the regular set for $Z_m=\int V_m$
and $Z_0=\int V_0$. A bilinear contributes six quadratic terms and its
scalar subtraction of six. A field-strength insertion contributes three
linear terms. The respective bounds are $b_{\rm bilinear}=6/m+6$ and
$b_{\rm strength}=3/\sqrt m$.

[MinorColumn](MinorColumn.lean) and [MinorField](MinorField.lean)
keep the original multiplication order. For the massless amplitude
$F$ of a mixed column, at arbitrary positions and $Z_0>0$,

$$
\frac{\int |F|}{Z_0}
\le\left(\prod_{i=1}^k\sum_a |Z_{l_i a}| b_a\right)\frac{Z_m}{Z_0}.
$$

Here $Z$ with field indices is the target mixing matrix.
[MinorIntegral](MinorIntegral.lean) proves the Wilson-weight bound
including the joint test factor
$\sum_x |s|^{4k}|f(\operatorname{position}_s x)|$ in latticeCorrelation.
[MinorLaw](MinorLaw.lean) proves integrability under the finite measures
above. Division by the vacuum occurs only after integration.

## Trace truncation

Suppose $m^{-1}\le N^b$, each relevant row sum is at most $A N^c$,
and $Z_m/Z_0\le C_0 N^d$. Then the absolute moment divided by $Z_0$
is at most $(12A)^k C_0 N^{(b+c)k+d}$.
[MinorGrowth](MinorGrowth.lean) and [MinorHeat](MinorHeat.lean)
apply the same squared-log heat schedule to every fixed column length
even at moving positions. Both partition functions include the retained
local trace term when the gauge measure contains it. Proving the ratio
bound on the fitted sequence remains open. The comparison mass enters
only this estimate. The physical overlap stays massless.
