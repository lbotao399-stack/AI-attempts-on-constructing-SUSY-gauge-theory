# Gauge heat in two nearby link fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1, C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC. Base main
**d703f1ed914352781f21ef6657534533da415794**.
Use the original plaquette deficit $E_{\rm tot}$ and the product
metric of [gauge heat §§1–3](overlap_thermal_flow_heat_dec24.md),
blob **892b98cfa598fabb775402fbba6ea52c89c30c01**.
We need derivatives in the initial links for
[the Haar term (3)](overlap_folded_transport_dec24.md).
All equations below are on a periodic gauge lattice in four
dimensions. No spin boundary enters the gauge evolution.

## 1. The analytic domains

Take a length $1\le R\le\beta^{4/5}$ and $\ell=1+\log\beta$.
For the Gaussian estimates take an auxiliary torus of side
between $\beta^4$ and $\beta^6$. The deterministic kernel
estimates hold also on the original larger torus.
Write $\partial$ for any forward coordinate difference, including
their action on link components, and $\partial^j$ for any ordered
product of $j$ differences. At initial smoothing length
$1\le a\le R$ assume in one frame, with $X_e=\log U_e$,
$$
 \begin{aligned}
 \left|\sum_{e\in I\ {\rm bonds}}X_e\right|
       &\le q\sqrt{|I|}\qquad (1\le |I|\le R),\\
 \|\partial^j X\|_\infty&\le q a^{-1/2-j}\qquad (0\le j\le 2),
                  \qquad q\sqrt R\,\ell^2\le c .
 \end{aligned}                                                       \tag{1}
$$
Here $I$ ranges over all positive axial runs and the link
algebra is the complexification of the imaginary quaternions.
Fixed constant multiples of $q$ are permitted by decreasing
$c$. We also use the maximum of the left sides divided by
their bounds at $q=1$ as the norm on this domain.
Constant factors in this norm will be absorbed by using smaller
concentric domains before each Cauchy estimate.

Use the logarithmic equation of gauge heat (4), with the
added site gauge velocity $b=d^*X$, $d$ the forward difference
on sites. Write $X(t)$ for the resulting logarithms and
$\bar U(t)=\exp X(t)$. On $0\le t\le C_0 R^2$, with $C_0$
fixed and $\lambda=(1+t)^{1/2}$, set $b_t=\max(a,\lambda)$.
Then
$$
 \left|\sum_{e\in I\ {\rm bonds}} X_e(t)\right|\le Cq\sqrt{|I|},
 \qquad \|\partial^jX(t)\|_\infty\le C_j q b_t^{-1/2-j}
                  \quad (0\le j\le 2).                              \tag{2}
$$
For $j>2$ fixed the derivative estimate holds with
$\lambda^{-j}$ in place of $b_t^{-j}$. These are holomorphic
estimates on (1).

Here are details including the later-time regularity. On the
free part use the initial difference estimates up to time $a^2$,
and after that the telescoping in gauge heat (5), taking the
last length at most $R$. For longer heat times the fixed factor
$\sqrt{1+C_0}$ suffices. The free heat convolution is a probability
mean of translates, so preserves every segment bound.
In the Duhamel term of gauge heat (4) assume (2) through the
current time with a larger constant. At time $u$, the nonlinear
term and its first difference cost respectively
$C q^2 b_u^{-2}$ and $C q^2 b_u^{-3}$. This follows by the
product rule with shifts since each quadratic term has a
difference, every higher term costs at most three factors of
the array, and $q\sqrt{b_u}$ is small. For $t\le a^2$ use zero
heat differences for orders zero and one and one difference
for order two, leaving one on the forcing in the latter two cases.
For $t>a^2$ put all differences on the heat kernel through $t/2$,
and at most one afterwards. Using its counting one-norm bounds
gives $C q^2\ell b_t^{-j}$ at order $j\le 2$. This closes
the continuity estimate and contributes at most
$C |I| q^2\ell$ to a segment, as required. Higher differences
follow inductively by splitting at $t/2$ and putting one
difference on the late heat kernel and all others on the forcing.
The latter contains a term bounded by
$C_j q b_u^{-1/2}\|\partial^j X(u)\|_\infty$. Its weighted integral
on $[t/2,t]$ is absorbed using $C_j q\sqrt\lambda\ll1$.
For $t\le1$ use bounded shifts. The constants may depend
on the fixed maximal order.

## 2. Varying the field in a common moving frame

On site arrays $z$ put
$(d_{\bar U}z)_e=\operatorname{Ad}_{\bar U_e}z_y-z_x$
at $e=(x,y)$. Its transpose uses the invariant **bilinear**
continuation. In addition to the reference field let a second
solution be $U'_e=e^{Y_e}\bar U_e$. Give it the same original
negative gradient velocity but site velocity
$$
                  b+d_{\bar U}^{\,*}Y .
$$
A site velocity $z$ adds $z_x-\operatorname{Ad}_{U'_e}z_y$
to the right-translated link velocity. At $Y=0$ the two
solutions agree. At general $Y$ this modification still
computes the original heat evolution on every gauge invariant
observable, by the time-dependent site transformation in
gauge heat §1. Analytic continuation gives the same germ at
complex backgrounds. For the perturbation equation write
$$
 \dot Y=-\Delta Y+\mathcal A_t Y+
           \tfrac12\mathcal Q_t(Y,Y)+O(\|Y\|_\infty^3),             \tag{3}
$$
where $\Delta=d^*d$ acts componentwise, and the two coefficients
are the first correction to the linear part and the exact
second derivative at zero. They are fixed-range analytic
functions of the reference links in the logarithmic chart.

We give useful local majorants. In each pointwise estimate take
absolute values and maxima over fixed neighborhoods for the
displayed fields and differences. For a link array $Z$,
$$
 \begin{aligned}
 |\mathcal A_t Z|
 &\le C q\big(b_t^{-1/2}|\partial Z|+b_t^{-3/2}|Z|\big),\\
 |\mathcal Q_t(Y,Z)|
 &\le C\big(|Y||\partial Z|+|\partial Y||Z|
                             +q b_t^{-1/2}|Y||Z|\big).
 \end{aligned}                                                       \tag{4}
$$
At zero reference the linear part is $-(B^*B+dd^*)=-\Delta$
for the linearized curl $B$ on links. At spatially constant
reference and constant perturbation, the original forces in
both equations start in total degree three. This is the
constant-array commutator calculation of gauge heat §1.
The common $b$ is zero there, and $d_{\bar U}^{\,*}Y$ starts
in degree two. Its site action has an extra vanishing factor
because the site velocity is constant. Differentiating the
chart for $e^Y\bar U$ does not lower these orders. Thus in
the degree-two part of the full equation every product contains
a difference after subtracting the value on constant arrays.
This proves (4) including the bounds on coefficients, since
$q^2/b_t\le C q b_t^{-3/2}$. A difference of order $j$ on a
coefficient at time $t$ gains at least $C_j\lambda^{-j}$
by (2) and its higher-order version. For the coefficient
without a difference on $Z$ one can use
$C_j q \lambda^{-3/2-j}$.

The same first bound applies to the linearization of the
reference equation itself by the identical constant-array
test. For variations of the coefficients in (4) in a
reference logarithm direction $P$ it gives
$$
 \begin{aligned}
 |(\delta\mathcal A_t)Z|
 &\le C\big(|P||\partial Z|
          +(|\partial P|+q b_t^{-1/2}|P|)|Z|\big),\\
 |(\delta\mathcal Q_t)(Y,Z)|&\le C|P||Y||Z| .
 \end{aligned}                                                       \tag{5}
$$
Here $P$ is the variation at time $t$. These estimates apply
also to complex inputs using absolute values only for bounding
the analytic coefficients.

## 3. Propagation kernels

Write $K_{t,u}$ for either linear evolution between times
$0\le u\le t$, specifying the relative equation (3) whenever
computing a gauge derivative. At $l=\sqrt{1+t-u}$,
for every fixed $j\ge0$ needed below,
$$
 \boxed{\displaystyle
 |\partial_x^j K_{t,u}(x,y)|\le C_j l^{-4-j}
                  e^{-c_0\,\operatorname{dist}(x,y)/l}.}             \tag{6}
$$
Positions label bonds by positive direction and starting vertex.
Only output differences are asserted here.

First the free kernel has (6). On the infinite lattice shift
each Fourier integration variable by an imaginary displacement
of size $c_0/l$ with sign chosen for decay. The multiplier
$e^{-2(t-u)\sum_{\mu\ {\rm axes}}(1-\cos p_\mu)}$ costs a
constant times $e^{-c(t-u)|\operatorname{Re}p|^2}$ there
on centered momenta. The difference multipliers cost
$C_j(|\operatorname{Re}p|+1/l)^j$. Integration gives (6),
including $t-u\le1$, and periodization preserves it at the
lengths used here.

For the perturbed kernel take the maximum of the absolute row
and column sums with weight $e^{c_1\operatorname{dist}(x,y)/l}$
and also the maximum weighted entry, with $c_1<c_0$.
On every subinterval of $[u,t]$ the weight at its own length
dominates this weight. Products cost the product of sum norms,
or one entry norm times the other sum norm. In the integral
of the free kernel from $v$ to $t$ times $\mathcal A_v K_{v,u}$
write $b=\sqrt{1+v-u}$ and $d_0=\sqrt{1+t-v}$.
The sum norm of the second factor through first derivatives
of $K$ is bounded by $C M q b^{-3/2}$, where $M$ bounds
the proposed sum norms times $b^j$ and entry norms times
$b^{4+j}$ for $j=0,1$. For the entry norm add $b^{-4}$.
Fixed shifts cost bounded weights. For $j=0,1$,
$$
   \int_u^t d_0^{-j} b^{-3/2}\,dv\le C l^{1/2-j}.
$$
Use the entry estimate on the earlier evolution when $b\ge l/2$,
and otherwise on the free factor of length $d_0\ge l/2$.
The integral costs $C M q\sqrt l$ in the proposed joint norm.
This proves the bounds by absorption. In particular the
difference from the free kernel is bounded in these norms by
$C q\sqrt l$. If $a\ge l$, (4) gives instead $C q l/\sqrt a$
by integrating $d_0^{-j}a^{-1/2}b^{-1}$.

For higher derivatives put all differences on the free factor
through $(u+t)/2$ and one on that factor afterwards. In the
late part use (4) and the coefficient difference estimates,
with $b$ comparable to $l$, to bound the differentiated second
factor in sum norm by $C_j M_j q l^{-3/2-(j-1)}$,
and with an additional $l^{-4}$ in entry norm. Here $M_j$
includes the previous orders. The same absorption proves (6).
This proof also permits fixed powers of distance divided by
$l$ in the sum estimates after decreasing $c_1$.

## 4. The first variation in a random direction

Use independent real standard normal coefficients $Z$ in the
three right-translated axes of every bond, as a device for
contracting two derivatives with the supplied product metric.
For $K_t=K_{t,0}$ of (3), $1\le r=\sqrt{1+t}\le C R$,
the norm of $K_t Z$ in (1) at $a'=\min(R,r)$ satisfies
$$
       \left(\mathbb E\|K_t Z\|_{(1),a'}^p\right)^{1/p}
                   \le C_p\ell\, r^{-3/2},\qquad 1\le p<\infty .   \tag{7}
$$
At each output coordinate the standard deviation, for real
and imaginary parts separately, of a difference of order $j$
is at most $C_j r^{-2-j}$ by (6) and the ball count. On a
segment of length $b$ the variance of its sum is at most
$$
       C r^{-4}\sum_{\substack{1\le i,k\le b\\
                             {\rm positions\ on\ the\ segment}}}
                      e^{-c'|i-k|/r}
              \le C' b r^{-3}.
$$
This follows by overlapping the two kernel bounds at the
same input. All segments have length much less than the side.
Taking the maximum over polynomially many coordinates,
differences and segments by the Gaussian tail and integrating
gives (7). This is the only use here of an upper bound on the
auxiliary period. It is not a uniform maximum of Gaussian
variables on the original exponential torus.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
