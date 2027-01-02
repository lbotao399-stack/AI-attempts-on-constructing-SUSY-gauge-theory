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

## Replacing the kernel and trace together

In the following comparison the auxiliary additive mass is zero. Write

$$
u=8(\log N)^2,\qquad k_{\rm tr}=\lceil3072(\log N)^2\rceil,\qquad
D_u=\tfrac12(1+\gamma_5\tanh(uH/2)),\quad E=C(D_u-D).
$$

[MinorShift](MinorShift.lean) factors the Grassmann Gaussian at
$CD+E$ into the original Gaussian times the Gaussian at $E$.
[MinorPerturb](MinorPerturb.lean) subtracts the constant term exactly
before estimating the finite exponential. The term with $j$ pairs
costs at most
$\left(\sum_{i,l}|E_{il}|/(2m)\right)^j/j!$
times the original column bound. [MinorSchedule](MinorSchedule.lean)
uses all $(12N^4)^2$ entries and proves that for $m^{-1}\le N^b$
and $p+b+9\le\log N$,

$$
\frac{\sum_{i,l}|E_{il}|}{2m}\le\frac{72}{N^{p+1}} .
$$

Let $r=\exp(L-L_{k_{\rm tr}})$ with the total and local log traces
of [HeatAllOrders](HeatAllOrders.lean). Write $F_u$ for the amplitude
with $D_u$ in place of $D$, keeping the reference integral fixed.
[MinorCombined](MinorCombined.lean) gives

$$
\begin{aligned}
B &= \prod_{i=1}^k\sum_a |Z_{l_i a}|b_a,\qquad
\varepsilon=\exp(196686/N^{p+1})-1,\\
|r F_u-F|&\le B\varepsilon V_m,\qquad
196686=196614+72 .
\end{aligned}
$$

[MinorContinuous](MinorContinuous.lean) proves integrability on the
regular set. Put $R=Z_m/Z_0$, with $Z_0>0$. If $2\varepsilon R\le1$,
the perturbed vacuum integral is nonzero. The normalized error satisfies

$$
\left|\frac{\int r F_u}{\int r F_u(1)}-\frac{\int F}{Z_0}\right|
\le 2B\varepsilon R(1+R).
$$

Here $F_u(1)$ is the heat amplitude with no insertion. The proof in
[MinorQuotient](MinorQuotient.lean) and [MinorRatio](MinorRatio.lean)
allows a complex perturbed vacuum. It does not assume its positivity.

Under the three polynomial bounds above, choose $p=(b+c)k+2d+s$ for
any integer $s\ge0$. [MinorRates](MinorRates.lean) and
[MinorLimit](MinorLimit.lean) prove convergence of the error times
$N^s$ to zero uniformly in the sites. The times $u$ and the truncation
degrees $k_{\rm tr}$ are independent of $s$. The theorem heat_joint_limit
includes tests with $\sum_x|g_N(x)|\le D_0 N^s$, $D_0>0$. In particular
one may use the original position weights with this bound.

The gauge measure is common to both sides. If it contains the local
factor $\exp(L_{k_{\rm tr}})$, the heat side has the full trace factor
and the overlap side still has the local one. This leaves a comparison
of actions on the fitted trajectory. Neither reflection positivity of
the auxiliary theory nor the required partition ratio follows from the
kernel estimate.
