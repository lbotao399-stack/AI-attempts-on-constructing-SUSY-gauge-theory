# Quasilocality of the exact Wilson source map

**24 November 2026.** This is a fixed-spacing statement for the Wilson regulator. It complements the volume-independent source estimate in `source_transfer_theorem.md`. The matrices and the canonical fermion operators below are those of that proof. It does not give a continuum estimate or a critical-mass trajectory.

## 1. The spatial matrices and explicit constants

The graph distance counts nearest-neighbor spatial steps. It is the periodic graph distance on a finite torus and the ordinary graph distance on the infinite cubic lattice. Each site carries the original adjoint color and two-spinor indices; the doubled column consists of annihilation operators followed by creation operators. No color or spinor sector is removed.

Keep `0<kappa<1/6`. To state constants, set

$$
\begin{aligned}
\mathrm{gap}&=1-6\kappa,\\
\mathrm{bound}&=\max\left\{
 \frac{2\kappa}{1-6\kappa},\frac{1+6\kappa}{2\kappa}\right\},\\
\mathrm{change}&=\max\left\{3,\frac{16\kappa^2}{(1-6\kappa)^2}\right\},\\
\mathrm{radius}&=\log\left(1+\min\left\{
 1,\frac{1-6\kappa}{24\kappa},
 \frac{1}{32\,\mathrm{bound}\,(33\,\mathrm{bound}+49\,\mathrm{change})}
 \right\}\right).
\end{aligned}
\tag{1}
$$

All four numbers are independent of the volume and of the link configuration, and `radius>0`. The existing matrices are

$$
P=A/(2\kappa),\qquad M=2\kappa B^{-1},\qquad
S=\begin{pmatrix}1&P^\dagger\\0&1\end{pmatrix}
\begin{pmatrix}M^{-1}&0\\0&M^T\end{pmatrix}
\begin{pmatrix}1&0\\P&1\end{pmatrix}.
\tag{2}
$$

The source proof gives

$$
\frac{1}{16\,\mathrm{bound}}\,1
\le S\le16\,\mathrm{bound}\,1.
\tag{3}
$$

## 2. Weighted inverse and square-root bounds

Fix a reference site. Multiply both halves of the doubled one-particle space by `exp(radius times distance from that site)`; call this diagonal multiplication `D` in this section only. On a finite torus it is bounded and invertible. If `u=exp(radius)-1`, each nearest-neighbor shift changes under conjugation by at most `u` in operator norm. Thus

$$
\begin{aligned}
\|DBD^{-1}-B\|&\le6\kappa u,\\
\|DPD^{-1}-P\|,
\|DP^\dagger D^{-1}-P^\dagger\|&\le3u.
\end{aligned}
\tag{4}
$$

Equation (1) implies `6 kappa u<=gap/4`. The inverse identity and the Neumann estimate give

$$
\begin{aligned}
\|(DBD^{-1})^{-1}\|&\le\frac{4}{3\,\mathrm{gap}},\\
\|DB^{-1}D^{-1}-B^{-1}\|
&\le\frac{8\kappa}{\mathrm{gap}^2}\,u.
\end{aligned}
\tag{5}
$$

The same inequalities apply to the transpose block, because its covariant shifts have the same range and norms. The change in the middle factor of (2) is consequently at most `change times u`. Each unweighted triangular factor has norm at most four; its weighted version has norm at most `4+3u<=7`. Expanding the difference of the three-factor product gives, term by term,

$$
\begin{aligned}
\|DSD^{-1}-S\|
&\le3u(\mathrm{bound}+\mathrm{change}\,u)(4+3u)
   +4\,\mathrm{change}\,u(4+3u)
   +12\,\mathrm{bound}\,u\\
&\le(33\,\mathrm{bound}+49\,\mathrm{change})u
\le\frac1{32\,\mathrm{bound}}.
\end{aligned}
\tag{6}
$$

For every nonnegative real `t`, (3), (6), and the resolvent identity therefore imply

$$
\|D(S+t)^{-1}D^{-1}\|
\le\frac1{t+(32\,\mathrm{bound})^{-1}}.
\tag{7}
$$

Use the convergent positive-matrix integral

$$
S^{-1/2}=\frac1\pi\int_0^\infty
 t^{-1/2}(S+t)^{-1}\,\mathrm dt.
\tag{8}
$$

Its weighted norm is bounded by the scalar integral in (7), which is exactly `sqrt(32 bound)`. Multiplication by `S` also bounds the positive half power. In block kernel form, for any two spatial sites,

$$
\boxed{
\begin{aligned}
\|(S^{-1/2})_{xy}\|
&\le\sqrt{32\,\mathrm{bound}}\,
 e^{-\mathrm{radius}\,\operatorname{dist}(x,y)},\\
\|(S^{1/2})_{xy}\|
&\le\left(16\,\mathrm{bound}+
               \frac1{32\,\mathrm{bound}}\right)
 \sqrt{32\,\mathrm{bound}}\,
 e^{-\mathrm{radius}\,\operatorname{dist}(x,y)}.
\end{aligned}}
\tag{9}
$$

Choose the reference site to be `y` when extracting a block from the weighted operator. The estimate is uniform in the torus size. The unweighted source norm in the companion proof is sharper; (9) supplies spatial decay.

## 3. Dependence on distant gauge links

Decay of a kernel by itself would not establish that its coefficients depend locally on the gauge background. The following uniform polynomial approximation supplies that additional property.

Since the sum of six covariant shifts has norm at most six, the exact series

$$
B^{-1}=\sum_{j=0}^{\infty}
 \left[\kappa\sum_{i=1}^3(T_i+T_i^\dagger)\right]^j
\tag{10}
$$

converges in operator norm. After the term of degree `n`, the remainder has norm at most

$$
\frac{(6\kappa)^{n+1}}{1-6\kappa}.
\tag{11}
$$

Every retained matrix element uses only paths with at most `n` edges, and hence only their links. Replace the inverse block in (2) by that finite sum. The resulting finite-range matrix differs from `S` in norm by at most

$$
\frac{32\kappa}{1-6\kappa}(6\kappa)^{n+1}.
\tag{12}
$$

There is also an explicit uniformly convergent polynomial series for the half inverse. With `upper=16 bound`, (3) gives

$$
\left\|1-S/\mathrm{upper}\right\|
\le1-\mathrm{upper}^{-2}<1,
$$

and

$$
S^{-1/2}=\mathrm{upper}^{-1/2}
 \sum_{j=0}^{\infty}\frac{\binom{2j}{j}}{4^j}
 \left(1-S/\mathrm{upper}\right)^j.
\tag{13}
$$

After degree `m`, its norm remainder is at most

$$
\mathrm{upper}^{-1/2}
 \frac{(1-\mathrm{upper}^{-2})^{m+1}}{\mathrm{upper}^{-2}}.
\tag{14}
$$

First fix `m` by (14). Then replace `S` in the resulting finite polynomial by the matrix from (12). Continuity of a fixed polynomial in operator norm and (12) make this second error arbitrarily small, uniformly in every volume and background. Multiplying by the same approximation to `S` treats `S^(1/2)` as well. This gives finite-range approximations whose coefficients depend only on links within that finite range. No inverse massless Dirac operator occurs.

On the infinite spatial lattice, the same bounded shift operators, norm series, and spectral interval define `B^(-1)` and `S^(+1/2)`, `S^(-1/2)` directly on the full one-particle Hilbert space. The finite-range approximations agree with the finite-volume ones on each sufficiently large embedded neighborhood. Thus the limiting source operators and their gauge dependence are consistent as the spatial box grows.

## 4. The bounded observable algebra actually obtained

Start with continuous functions of finitely many compact spatial links and with the canonical fermion creation and annihilation operators at finitely many sites. Complete their tensor-product algebra in operator norm, with the canonical anticommutation relations and the usual local gauge action retained. Its gauge-invariant subalgebra is the time-zero physical algebra used here.

For a row of coefficients, the canonical anticommutation relations bound the norm of the corresponding linear fermion operator by its Euclidean row norm. Equations (10)--(14) therefore show that every half-conjugated field in the exact source map belongs to this norm completion. Finite products and sums have the same property. In particular, every bounded-coefficient local Majorana polynomial has a quasilocal physical image if the polynomial is gauge invariant.

This proves consistency of the full stated fermionic source algebra, rather than compactness of gauge-link functions alone. The map from Grassmann polynomials remains linear rather than multiplicative at a coincident time; its contact terms are exactly those in the companion proof.

The algebra just specified does not contain unbounded electric-field generators. No uniform electric-energy estimate or local normality on the larger algebra of all operators on a local gauge Hilbert space is proved here. Time-ordered correlations of the stated bounded physical algebra, together with their reflected adjoints, are the objects used for the fixed-spacing spacetime limit. The finite-volume Hamiltonian exists on the physical Hilbert space; its continuum limit and a strongly continuous infinite-volume dynamics are separate questions.
