# The bare ghost Taylor derivative on the periodic Fourier grid

Independent written review by OpenAI Codex for Li Botao, 25 November 2026. For a simple gauge group and fixed transverse color, let $B_\mu(k)$ be the original raw second derivative in the continuous external variable $t$ of the color trace of `lowerJet` at $t=0$, with boost $e_0$ and mark $(\operatorname{coord}1,b)$. At real momenta this trace is real and has the factor $4C_A\sin^2 k_1$ for every $t$. At $k=0$ it vanishes identically in $t$ for $\mu>0$, hence $B_\mu(0)=0$. [Exact bare bubble](OctoberBareGhostBubble.lean#L12-L23) · [Ghost determinant sign and Taylor factor](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L154-L179)

The integer side $n$ gives $n^4$ sites. With $h=2\pi/n$, the grid points are $k=h\,\mathrm{lift}(p)$ for $p\in(\mathbb Z/n)^4$, with $-n/2<\mathrm{lift}(p)_i\le n/2$. Even $n$ retains $+\pi$ once per coordinate, and odd $n$ has no boundary coordinate. This is precisely the right-closed box of the all-cell bound. On the funded family $n=\mathrm{period}(p)\,\mathrm{denominator}(N)$ is divisible by four. The normalized weighted sum is $(2n^4)^{-1}\sum B_\mu=h^4[2(2\pi)^4]^{-1}\sum B_\mu$, with each residue counted once. [Site cardinality and lifts](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Site.lean#L17-L58) · [Momentum](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/CellFourier/Mesh.lean#L18) · [Grid average](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/Loops/Fourier.lean#L18) · [Cube and volume normalization](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L20-L29) · [Funded side](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Scale.lean#L67-L76)

Put $\rho=\max(\mu,h)$, with $0<\mu\le1/4$ and $n\ge26$, so $h\le\rho\le1/4$. The input bounds with constants $A,C_G$ are $|B_\mu(k)|\le A/(\mu+|k|)^4$ on the box and $|B_\mu(k)-U(k)|\le616|C_A|/|k|^2+C_G\mu^{20}/|k|^{24}$ for $\mu\le|k|\le1$. The homogeneous comparison is

$$
U(k)=4C_A\left(-2k_1^2|k|^{-6}+8k_1^2k_0^2|k|^{-8}\right).
$$

At nonzero grid points $\mu+|k|\ge\rho$. The number of centers with $|k|\le R$ is at most $(2R/h+1)^4$. Therefore $h^4\sum_{0<|k|\le2\rho}|B_\mu(k)|\le625A$, and $h^4\sum_{|k|>1}|B_\mu(k)|\le(2\pi)^4A$. All grid sums below count distinct periodic residues. [All-cell jet estimate](OctoberBareBlochCube.lean#L155-L165) · [Shell comparison](OctoberGhostDiscretization.lean)

On $2\rho<|k|\le1$, decompose into shells $R/2<|k|\le R$ with $R=2^{-j}$. Every occupied shell has $R\ge h$, hence contributes at most $324 R^2$ to $h^4\sum |k|^{-2}$. Summation gives $324/(1-1/4)=432$. Alternatively take $L<|k|\le2L$ with $L=2^{j+1}\rho$, $j\ge0$. There are at most $(5L/h)^4$ points. The geometric sums give

$$
h^4\sum_{\substack{2\rho<|k|\le1\\\mathrm{grid}}}\mu^{20}|k|^{-24}\le\frac{625}{2^{20}-1},\qquad
h^5\sum_{\substack{2\rho<|k|\le1\\\mathrm{grid}}}|k|^{-5}\le\frac{625h}{2\rho(1-1/2)}\le625.
$$

Each centered grid cube has side $h$, volume $h^4$ and maximal Euclidean displacement $h$. At a shell center $|k|>2\rho$ the whole cube has norm at least $|k|/2$. Direct differentiation gives $|U(x)|\le40|C_A||x|^{-4}$ and $|\nabla U(x)|\le4(2\cdot8+8\cdot12)|C_A||x|^{-5}=448|C_A||x|^{-5}$. Hence replacing $h^4\sum U(k)$ by the integral over those cubes costs at most $448\cdot32\cdot625|C_A|$. The cubes lie inside the fundamental box since $1+h<\pi$. Their symmetric difference from $\rho<|x|\le1$ lies, up to null boundaries, in $\rho\le|x|\le3\rho$ and $1-h\le|x|\le1+h$. Its integral of $|U|$ is at most $80\pi^2|C_A|\log 5$, using $(1+h)/(1-h)\le5/3$.

The spherical means of $k_1^2/|k|^2$ and $k_1^2k_0^2/|k|^4$ are $1/4$ and $1/24$. Consequently the angular mean of $|k|^4 U(k)$ is $-2C_A/3$. The weighted continuum integral on $\rho<|k|\le1$ is $-C_A\log(1/\rho)/(24\pi^2)$. Altogether

$$
\left|\frac1{2n^4}\sum_{\substack{p\in(\mathbb Z/n)^4\\\mathrm{counting}}} B_\mu(h\,\mathrm{lift}(p))
+\frac{C_A}{24\pi^2}\log(1/\rho)\right|
\le\frac{(625+(2\pi)^4)A+625C_G/(2^{20}-1)+(266112+8960000+80\pi^2\log5)|C_A|}{2(2\pi)^4}.
$$

The cutoff $h$ enters the logarithm when $\mu<h$. Recovering the coefficient with denominator $\log(1/\mu)$ requires $\log(1/\rho)/\log(1/\mu)\to1$. The finite external momentum difference of the determinant would additionally require a bound on the Taylor remainder on the corresponding discrete external step. [Continuum angular identity and coefficient](OctoberGhostContinuum.lean)
