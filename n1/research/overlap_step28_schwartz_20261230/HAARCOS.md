# Exact Haar factor on a common neighborhood

[Construction](CONSTRUCTION.md) · [Existence of a density](LOCALHAAR.md) · [Gaussian comparison](GAUSSIAN.md) · [Verification](VERIFY.md)

[`LocalHaar.uniform` and `Window.law_on`](ChargeLimit/HaarUniform.lean)
give **two positive radii independent of the finite set $E$**.
Use the sup distance on the link product and the sup norm on the
three real coordinates of every link. Write $\Phi$ for the actual
ordered link map, $\mu_E$ for product probability Haar and $du$ for
product Lebesgue measure. There are $0<a\le 1$ and $d>0$ such that
for each $E$ there is one $J_E>0$ with

$$
 \int f(g)\,d\mu_E(g)=
 J_E\int_{\|u\|_\infty\le a}
 \left(\prod_{i\in E}|\cos u_{i,1}|\right) f(z\Phi(u))\,du .
$$

Here $z$ is arbitrary and $f$ is any continuous real function with
$f(zy)=0$ when $\operatorname{dist}(y,1)>d$. The inverse chart reads
$\Phi(u)$ back to $u$ throughout the closed integration box. The
constant is the value of the density at zero. It cancels when comparing
two localized integrals on the same link set. We use no volume-independent
lower bound for $J_E$.

## Why the middle angle appears

In zero-based indexing the generators in the ordered product use
$T_j=-i\sigma_j/2$. [Conjugation by the factors to the right](ChargeLimit/HaarColumn.lean)
gives the [three columns](ChargeLimit/HaarColumns.lean) of the single-link
coordinate derivative after translating the image to the identity.
With $c_j=\cos u_j$ and $s_j=\sin u_j$ they form the matrix

$$
 \begin{pmatrix}
 c_1 c_2 & s_2 & 0\\
 -c_1 s_2 & c_2 & 0\\
 s_1 & 0 & 1
 \end{pmatrix}.
$$

[`cosine`](ChargeLimit/HaarCosine.lean) proves that the signed determinant
is $c_1$. [`factor`](ChargeLimit/HaarCentral.lean) then uses the block
diagonal differential. The half angle in the fundamental representation
has already been included in the conjugation calculation. In particular
the [logarithmic bound](ChargeLimit/HaarCentral.lean) on the whole box is

$$
 -\sum_{i,j}u_{i,j}^2\ \le\
 \log\prod_i |\cos u_{i,1}|\ \le\ 0 .
$$

## Identifying the actual density

The earlier [local formula](LOCALHAAR.md) averages a compact test kernel
over translations. [`jac_comp`](ChargeLimit/HaarCocycle.lean) differentiates
the coordinate composition rule. [`pull`](ChargeLimit/HaarPull.lean)
transports the kernel, including both directions of the comparison of
its domain indicators wherever the kernel is nonzero. Left invariance
therefore identifies the density with its value at zero times the
Jacobian on the needed support, as proved in
[`density_jac` and `exact_density`](ChargeLimit/HaarExact.lean).
The [outer radius](ChargeLimit/HaarCommon.lean) comes from a single-link
product neighborhood. The [inner radius](ChargeLimit/HaarCommonCore.lean)
transfers from one link by evaluating each component separately.
All statements are local and require no global choice of angles.
