# A Gaussian evaluation bound for the original Wilson link

At bare Wilson stiffness $\beta\ge0$, fix one fine link and all its exterior data. Its conditional density on $SU(2)$ is proportional to $k(U)F(U)$ against Haar probability. Here $k$ is the Wilson one-link staple exponential and $F$ the norm of any fixed-degree complementary gluino tensor, including its full comass, with the [five Laurent powers](five_mode_link_window.md). The image of a fixed adjoint unit vector under this link has density at most $18\beta+24$ against uniform sphere probability. When $F$ is an everywhere nonnegative scalar Pfaffian, the density is at most $6\beta+8$. These bounds also cover fixed left and right gauge rotations and the inverse link. The smaller constant applies to the positive forced-box action in the [signed restoration](mean_spatial_plaquette_gap.md).

**A plane through a fiber.** Let $v$ be the specified unit color vector. At a lift $U_*$ of its image use the quaternions
$$
 U(x)=U_*\frac{1+i x\cdot\sigma}{\sqrt{1+|x|^2}},\qquad x\in v^\perp .
$$
Identify the plane with Euclidean $\mathbb R^2$ by an orthonormal basis. In each radial direction this is the [one-link geodesic](../depth_two/three_leaf_review.md) at angle $u=\arctan |x|$. The sphere disintegration averaged over the stabilizer lifts uses the probability $d^2x/[\pi(1+|x|^2)^2]$, since its radial angular measure is $\sin(2u)du$. For fixed $x$ the uniformly chosen stabilizer may be conjugated through this exponential at the cost of rotating $x$ in the plane, preserving $d^2x$. Thus averaging over the stabilizer and this plane reconstructs full Haar measure.

Let $T$ be the complementary tensor. Then $Q(x)=(1+|x|^2)^2T(U(x))$ is a tensor polynomial of total degree at most four. Indeed along each line through zero it is a degree-four polynomial by the five-mode calculation. It is smooth at zero, hence agrees on every such line with its multivariate Taylor polynomial through degree four. This also proves the claim for an everywhere nonnegative scalar Pfaffian, with $Q(x)\ge0$.

The log staple is linear on the ambient quaternion, with coefficient vector of length at most $6\beta$. The distance from $U(x)$ to the affine tangent point $U_*(1+i x\cdot\sigma)$ is $\sqrt{1+|x|^2}-1\le |x|^2/2$. Thus for the real planar covector $w$ obtained by differentiating the log staple at zero,
$$
 k(U(x))\ge k(U_*)e^{w\cdot x-3\beta|x|^2}.
$$
Combining both denominator factors and $(1+|x|^2)^{-4}\ge e^{-4|x|^2}$, the unnormalized integral on the plane is bounded below by
$$
 \frac{k(U_*)}{\pi}\int_{\mathbb R^2}
           \|Q(x)\|\exp(w\cdot x-c|x|^2)\,d^2x,\qquad c=3\beta+4.       \tag{1}
$$
Translating to the Gaussian center $w/(2c)$ and scaling by $\sqrt c$, evaluation at the original origin is evaluation at $y=-w/(2\sqrt c)$. The translation multiplies the integral by $e^{|y|^2}/c$ when normalized Gaussian probability $e^{-|x|^2}d^2x/\pi$ is used.

**Everywhere positive Pfaffian.** A nonnegative real bivariate quartic is a sum of squares of real quadratics: homogenize to a nonnegative ternary quartic, use Hilbert's theorem, and dehomogenize. Continuity gives nonnegativity also at infinity in the homogenization. For degree at most two, the Gaussian polynomial reproducing kernel has diagonal $2+2|y|^4$. Indeed the orthonormal basis consists of $1$, $\sqrt2 x_i$ for $i=1,2$, $(2x_i^2-1)/\sqrt2$ for those two coordinates and $2x_1x_2$. Evaluation and Cauchy–Schwarz for each square give the bound $2e^{|y|^2}$ times its normalized Gaussian integral. Here $(1+s^2)e^{-s}\le1$ for $s\ge0$ follows by differentiation. After translation and scaling, (1) is at least $k(U_*)F(U_*)/(2c)$. Average in the stabilizer: the left side is bounded above by the total one-link integral; the center on the right averages to the unnormalized sphere density at the specified orientation. Division by the integral proves $2c=6\beta+8$. [Hilbert's ternary-quartic theorem, Powers, Reznick, Scheiderer and Sottile](https://doi.org/10.1016/j.crma.2004.09.014)

**Arbitrary complementary tensor.** Under normalized planar Gaussian measure let $K_4(z,y)$ denote the reproducing kernel for total degree at most four, obtained by multiplying the one-dimensional orthonormal Hermite polynomials. On its diagonal, at $s=|y|^2$,
$$
 K_4(y,y)=3+6s^2-\tfrac83s^3+\tfrac23s^4\le3e^s.                       \tag{2}
$$
The polynomial follows by summing squared products through total degree four. To check the inequality use the Taylor polynomial for $e^s$ through degree six. After subtracting the displayed diagonal, dividing by $s$ and multiplying by 240, the polynomial is $s^5+6s^4-130s^3+760s^2-1080s+720$. Its Sturm signs at zero and positive infinity are respectively $+---++$ and $+++--+$. Both have two sign changes, and the polynomial is positive at zero. [Exact Gaussian and Sturm check](verify_planar_link_density.py)

Reproduce any scalar polynomial of degree at most four at $y$ using the Gaussian measure of precision two. The kernel of that measure is $K_4(\sqrt2 x,\sqrt2 y)$. By the kernel Cauchy–Schwarz inequality and (2) it has modulus at most $3e^{|x|^2+|y|^2}$. Consequently its absolute integral gives
$$
 |Q(y)|e^{-|y|^2}\le 6\int |Q(x)|e^{-|x|^2}\,d^2x/\pi .
$$
The same inequality holds in any tensor norm by evaluating a norm-one linear functional supporting the value at $y$ and bounding its modulus elsewhere. Returning to (1) yields the all-degree orientation bound $6c=18\beta+24$. This proof also covers a vanishing center tensor. Conditional probabilities are taken where their normalization is positive.

**Wilson gap and signed source consequence.** Use $D=6\beta+8$ in (1) of the [integrated three-plaquette theorem](mean_spatial_plaquette_gap.md), since the target-box comparison forces a nonnegative Pfaffian on the full one-link fiber. With the [exact squared-chord cap area](near_threshold_spatial_box_comparison.md) this gives every fixed $m=-b/\beta$ with
$$
  0\le b<\frac{1}{72\sqrt{3(5/2+\pi/(2\sqrt3))}}
$$
an even ground space and an odd excitation at least $c_bN/(\ell\beta)$ in physical energy at fixed spatial side $\ell$. The explicit $D^{-11/10}$ mass slack and fine-energy lower bound of that theorem also use this smaller $D$, since its logarithmic-volume comparison requires only $D/\beta$ positive and finite. For each fixed strict mass margin the [all-degree cofactor bound](arbitrary_time_signed_cofactor.md) applies after the forcing comparison; thus the smaller coefficient controls all original signed minors there. The full $18\beta+24$ bound is available when conditioning the unmodified absolute comass directly.
