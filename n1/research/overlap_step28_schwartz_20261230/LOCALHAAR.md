# Actual Haar law in translated ordered coordinates

[Construction](CONSTRUCTION.md) · [Laplace prefactor](GAUSSIAN.md) · [Disintegration](TREEHAAR.md) · [Haar exponent](VOLUME.md) · [Verification](VERIFY.md)

[`LocalHaar.coordinate_law`](ChargeLimit/HaarLaw.lean) treats any finite
product $G=\mathrm{SU}(2)^E$ with the paper's product probability law
$\mu$. Write $\Phi(u)$ for the ordered three-axis product link by link
and $X=(\mathbb R^3)^E$. There exist radii $a,d>0$ and a single real
function $w$ continuous on $\overline B_X(0,a)$, with $w(0)>0$, such that

$$
 \int_G f(g)\,d\mu(g)=
 \int_{\overline B_X(0,a)} w(u) f(z\Phi(u))\,du.
$$

The conclusion holds for **every** center $z\in G$ and every continuous
real $f$ vanishing when $z^{-1}g$ is outside the closed $d$-ball at the
identity. The real measure is the usual product volume. The same
density works for all centers. The [exact cosine formula](HAARCOS.md) strengthens this statement
by giving common radii for all $E$ and identifying $w/w(0)$ on the
support needed in the formula.

## Derivation

Use the analytic [ambient inverse](ChargeLimit/CoordinateLog.lean)
to form $T_x(u)=\log(x^{-1}\Phi(u))$ and the actual Jacobian
$J(x,u)=|\det D_uT_x(u)|$. On a [closed product neighborhood](ChargeLimit/HaarRegular.lean)
the two readback identities hold, the Jacobian is continuous and
positive, and $J(1,0)=1$.

Take $k(v)=\max(d-\|v\|,0)$ for a smaller $d$. For a test at the
identity, average $k(v) f(x\Phi(v))$ in $x$ and $v$. Right invariance
first gives $(\int k)(\int f\,d\mu)$. In the reverse calculation
the [support relations](ChargeLimit/HaarBump.lean) place $x$ in the
closed group neighborhood $S$ and $v$ in the image of $T_x$ whenever
the integrand is nonzero. This justifies the
[real change of variables](ChargeLimit/HaarTransport.lean). Hence

$$
 w(u)=\frac{\int_S J(x,u)k(T_x(u))\,d\mu(x)}{\int_X k(v)\,dv}.
$$

[Compact domination and support positivity](ChargeLimit/HaarPositive.lean)
give continuity and a strictly positive value at zero. Left invariance
moves the test to the requested center. This argument uses the actual
Haar law throughout and makes no assumption about a flat coordinate
density.
