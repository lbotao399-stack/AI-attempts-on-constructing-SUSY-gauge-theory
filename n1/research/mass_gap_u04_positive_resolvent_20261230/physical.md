# Squared mass cancels at finite cutoff

### Return to the physical mass

Use the [single resolvent](comparison.md) at $p=2$. On admitted configurations $0\le h_i\le1$ when $0\le m\le1$. Define

$$
v=\frac{t^2}{1+t^2},\quad k=1+t^2,\quad
s^2=m^2+(1-m^2)v,\quad
w_i=v(1-h_i),\quad a_i=h_i+w_i.
$$

The $a_i$ are the squared singular values at $s$. Each is at least $v>0$. In the original coordinates the response is

$$
Y=\tfrac14\sum_i\frac{w_i}{a_i}=k X_1-\frac{N t^2}4.
$$

A unit slot gives zero and a zero slot gives $1/4$. The term $Nt^2/4$ is generally large. It is retained until the change of center. At $m=1$ the response is zero.

For one slot abbreviate $h=h_i$, $w=w_i$, $a=h+w$. The scalar comparison applies to $w>0$, with equality in the middle and lower terms for $w=0$,

$$
h^2+e^{-2}w^2\le a^2 e^{-2 w/a}\le h^2+w^2\le h^2+v^2.
$$

For the other direction use $h^2+(1-h)^2\ge1/4$ to obtain

$$
h^2+\frac{v^2}{4e^2}\le (1+v^2/e^2)(h^2+e^{-2} w^2).
$$

The eighth root, product and $1+u\le e^u$ give the pointwise bounds

$$
\rho_2(A_m,\sqrt{v/(2e)})\le
e^{Nv^2/(8e^2)} p_s e^{-Y},
\qquad p_s e^{-Y}\le \rho_2(A_m,\sqrt v).
$$

No sharpness is asserted for the factor $1/2$ in the lower squared radius. The [general scalar argument](WardResolventUniform.lean) uses the larger of $h$ and $1-h$ and works for every integer power. See [thresholds](WardResolventRamp.lean), [physical cap](WardResolventCeiling.lean), [exact response](WardResolventPhysical.lean), [product](WardResolventTangent.lean), [admitted support](WardResolventNative.lean) and [integrated identity](WardResolventDeficit.lean). Integrating against $g$, centering and dividing by $Z_m>0$ proves the [two directions](WardResolventControl.lean) in the [guide](README.md).

### One derivative, arbitrary extensive coefficient

Write $s(r)=\sqrt{(m^2+r^2)/(1+r^2)}$ and $s_*(z)=s(t\exp(kz/2))$, with $k$ frozen at $1+t^2$. Direct differentiation gives

$$
s_*(0)=s,\qquad (s_*^2)'(0)=s^2-m^2,\qquad
\left.\frac{d}{dz}\log Z_{s_*(z)}\right|_{z=0}=\mathbb E_sY.
$$

The last equality follows by differentiating the positive additive shift and removing $(1+r^2)^{N/4}$, including that factor's derivative. This uses [the derivative of the integrand](WardResolventSpeed.lean) on [a positive scale](WardResolventScale.lean) and [finite measure domination](WardResolventDifferentiate.lean). See [the calibrated path](WardResolventMassJet.lean) and [the derivative of log total](WardResolventLog.lean).

For any real $A$, let

$$
F(z)=\log Z_{s_*(z)}-\log Z_m-A(s_*(z)^2-m^2).
$$

Exactly $B=F(0)-F'(0)$. Thus $|F(0)|\le b$ and $|F'(0)|\le d$ imply $|B|\le b+d$. Neither the arithmetic nor the [Lean identity](WardResolventCancel.lean) needs a bound on $A$. Subtracting an asymptotic leading value with uncontrolled error would not by itself establish the two residual bounds.

### Use of the enlarged disk in the written construction

This application is conditional on the cited original analytical inputs. The Lean theorem takes the two real bounds explicitly. The [quadratic extraction](../post100_actual_physical_source20_20261230/B1/U1-851-actual-quadratic-mass-numerical-pressure-and-bounded-higher-scalar-source-dec30.md) and [positive trace identity](../post100_actual_physical_source21_20261230/B1/U1-851-actual-quadratic-pressure-positive-sea-trace-and-multiscale-missing-shell-source-dec30.md) concern the original fixed fits and gauge history at the selected physical volume. In the notation of those sources let $\xi=(m/a)^2$. The needed disk input, after normalizing by $Z_0$, is

$$
\log(Z_{a\sqrt{\xi}}/Z_0)=b_{2,N}\xi+G_N(\xi),\qquad
|G_N|\le C,\quad |\xi|<R_N=c_0^2/\beta_N^2,
$$

with $G_N$ holomorphic there. This uses the bounded higher scalar together with the bounded log of the remaining even factor close to one. It does not follow just from the existence of a polynomial or from a bound on the positive real axis. Real parts suffice on the real interval.

Take $m=a\rho$ with $\rho^2$ and $s^2/a^2$ in $[0,\theta R_N]$, $0<\theta<1$ fixed, by taking the selected mass small enough and $v=c^2 a^2/\beta_N^2$ with $c$ small enough. Use $A=\operatorname{Re}b_{2,N}/a^2$. Then $|F(0)|\le2C$. At $s^2/a^2$, Cauchy on a circle of radius $(1-\theta)R_N/2$ gives $|F'(0)|\le2C\theta/(1-\theta)$ since the squared argument advances at speed $(s^2-m^2)/a^2$. At fixed physical side $N=12n^4=O(a^{-4})$ and $Nv^2=O(\beta_N^{-4})$.

Consequently a uniform bound on $D$ suffices at the lower radius. A uniform pressure bound at the upper radius implies a bound on $D$. One may decrease $c$ by a fixed factor, using monotonicity in the pressure threshold. This gives equivalence for the **existence** of a sufficiently small fixed positive radius coefficient at this scale. It does not upgrade the disk to a larger scale.

The [two positive masses approach](../post100_actual_physical_source43_20261230/B7/U04-actual-p2-soft-pressure-positive-two-mass-chi-square-source-dec30.md) uses a full likelihood second moment as a sufficient input. Here the unproved input is a one-sided exponential moment of a first derivative on a single law. The [finite event test](history.md) specifies it without sampling a derivative of any moving spectral projector. The full $P_2$ majorant also dominates a restriction to finitely many determinant degrees by termwise positivity, as used in [#1837](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1837). The latter restriction can be cheaper and its boundedness need not imply the present full estimate.
