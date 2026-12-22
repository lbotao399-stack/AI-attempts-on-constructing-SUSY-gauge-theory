# A full Haar chart with transverse conditional variations

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08, D01 and D02. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **0f5e9b52f496bce4b2857d8d1adfb1f4e71025e3**.

## 1. Box law and change of density

Use the [moving cell §1](wilson_moving_cell_dec15.md) box law
and output $\mathcal E$ with
$$
 \epsilon=g^{4/29},\quad L=\lceil\epsilon^{-1}\rceil,\quad
 n=L^4,\quad \rho=\epsilon^{-2},\quad\delta=a/L.
$$
Here $a>0$ is a sufficiently small fixed number in the cell test.
Inside a rectangular box fix all links other than internal ones,
with positive auxiliary multiplier $W$ satisfying
$$
 |\log W(U)-\log W(V)|
 \le \epsilon^{-17/8}
             \sum_{e\ {\rm internal\ box\ links}} |U_e-V_e|.
                                                               \tag{1}
$$
The fundamental chord is the Euclidean quaternion distance, equal to the
fundamental operator norm of the difference. Integrate against product
probability Haar with action $S_W/g^2$, $S_W$ containing
$2|1-U_f|^2$ for each positive plaquette $f$ with product $U_f$.
Use disjoint cubes of $L$ sites per side, all vertices strictly inside
the box. Call a cube smooth when
$$
        \sum_{f\ {\rm internal\ cube\ faces}} |1-U_f|^2\le\delta^2 .
$$

For any $j$ specified cubes take a gauge-invariant event on the internal
links of each, implying smoothness. We compare the probability of their
intersection to that under a tilted law. First average $W$ over site
rotations on all these cubes, including the action on **incident**
links outside the cubes. All changed links are internal to the box.
This preserves (1) since simultaneous rotations act by isometries. It
preserves both integrals defining the probability by invariance of
the action, Haar and events. Denote the averaged weight by $\bar W$.

On one cube write
$$
 \mathcal L(U)=\left(\sum_{e\ {\rm internal\ cube\ links}}
                                 |1-U_e|^2\right)^{1/2},
 \quad M=L^4(1+\log L)^2,\qquad
 \omega(U)=\frac{\exp(-M\mathcal L(U))}
                  {\int \exp(-M\mathcal L(GU))\,dG}.
                                                               \tag{2}
$$
Here $G$ acts by left endpoint multiplication and inverse right
endpoint multiplication, and $dG$ is product site probability Haar.
Each orbit integral of $\omega$ is one. Multiply the averaged law by
the product of these $j$ factors. This preserves the partition by
independent orbit integration, including when the cubes are adjacent.
Each factor only uses internal links of its own cube, and
$$
 |\log\omega(U)-\log\omega(V)|
 \le 2M\left(\sum_{e\ {\rm internal\ cube\ links}}
                                      |U_e-V_e|^2\right)^{1/2}.
                                                               \tag{3}
$$
Indeed the numerator obeys this estimate with $M$ by the reverse
triangle inequality and so does the integrated denominator.

By [tree roots §2](wilson_tree_roots_dec16.md), on every smooth orbit
some frame has $\mathcal L\le C L\delta=C a$. Rotating further at
every site by chord at most $a/L^2$ adds at most $4a$.
The Haar volume of this set is at least $(c a^3 L^{-6})^n$ by
the three-dimensional unit sphere volume element. Hence, for $C_0$
larger than $C+4$, the $\omega$-weighted orbit mass outside
$\mathcal L\le C_0 a$ is at most
$$
                 \exp(-(C_0-C-4)a M+C_a n\log L)\le1/2
$$
eventually. The original intersection probability is thus at most
$2^j$ times the probability under the tilted law of the same
intersection **with** all $j$ chart conditions $\mathcal L\le C_0a$.
This comparison precedes all conditioning on incident links.
In particular it requires no invariance of the law with those
individual links fixed.

## 2. The conditional plane

Fix one cube and now all other links. In the principal exponential
chart use real angles $X_e$ with fundamental generators
$-\mathrm i\sigma_i/2$ for the three Pauli matrices $\sigma_i$.
The cut point is Haar null. The chart condition implies
$\|X\|_2\le C_1 a$ with counting norms. Take the auxiliary periodic
cube on the same sites. Use the real transverse mean-zero link space
of [residual symbol §§1–2](wilson_residual_symbol_dec13.md), with
the squared curl norm $\|\mathrm d A\|_2^2$ on positive faces.
Restrict to arrays zero on wraps and on every internal edge incident
to any noninternal face. This subspace is the space of variations.
Its elements are determined by the internal array. Write $T$ for
inclusion from its curl metric into ordinary link coordinates, padding
wraps by zero when using the periodic lattice. Its norm and each
scalar row satisfy
$$
           \|T\|\le C L,\qquad \|T\|_{2\to\infty}\le C.              \tag{4}
$$
Indeed on a dyadic shell of centered integer frequencies of maximum
norm in $[j,2j)$, $j=1,2,4,\ldots$, the unrestricted inclusion
has norm at most $C L/j$ by the curl symbol. A unitary Fourier row
there has norm at most $C j^2/L^2$. The squared row bound follows
by summing $C j^2/L^2$ over the shells. Orthogonal restriction in
the curl metric preserves both upper bounds.

Disintegrate the full exponential coordinate Lebesgue measure by
freezing the ordinary orthogonal complement of the variation space.
Use curl-orthonormal coordinates on each affine section. The constant
Jacobian cancels from the conditional probability. Haar retains its
smooth local density. Faces affected by the variation are all internal,
so the only varying action comes from
$$
 S(X)=\tfrac12\|\mathcal F(X)\|_2^2,\qquad
 \mathcal F(X)=(2(U_f(X)-1))_{f\ {\rm internal\ cube\ faces}}.
$$
$D\mathcal F(0)T$ is an isometry by the generator normalization
and absence of curl on noninternal faces. Derivatives of the face
functions through order three are bounded near zero, with bounded
stencil multiplicity. In particular
$$
 \|(D\mathcal F(X)-D\mathcal F(0))T\|_{\rm HS}\le C\|X\|_2,           \tag{5}
$$
where the Hilbert–Schmidt norm is over real coordinates. For each
face row sum the local angle sizes times the row bound (4), square
and sum.

On any section admitting a smooth completion in the chart condition
take one such $X_0$. All these completions are within $6\delta$ of
$X_0$ in the curl norm on differences. In fact throughout the segment
between two completions $\|X\|_2\le C_1a$, so integrating (5) and
using the isometry gives
$$
 (1-C C_1 a)\|X-X_0\|_c
            \le \|\mathcal F(X)-\mathcal F(X_0)\|_2\le4\delta .
$$
Here $\|\cdot\|_c$ denotes the curl norm. This argument does not
bound the curl of the frozen coordinates by the plaquette norm.
On the whole curl ball of radius $64\delta$ around $X_0$, (4) gives
$\|X\|_2\le C_2 a$ and integration of (5) gives
$\|\mathcal F(X)\|_2\le C_3\delta$. Choose $a$ small enough for
the whole ball to be inside the chart.

## 3. Precision and probability comparison

Throughout that ball,
$$
 \begin{aligned}
 \|\nabla_c^2 S(X)-1\|_{\rm HS}&\le C_4 a,\\
 \|\nabla_c^2 S(X)-\nabla_c^2 S(X')\|_{\rm HS}
                 &\le C_5 L\|X-X'\|_c .                              \tag{6}
 \end{aligned}
$$
The Gram part follows from (5) and the same row estimate with
$\|X-X'\|_2$ on the right. The second part is $T^* A T$ with
$A$ the sum of the real face-coordinate Hessians times the
corresponding components of $\mathcal F$. Bounded stencil
multiplicity and the row bound give
$\|AT\|_{\rm HS}\le C\|\mathcal F(X)\|_2$ and for its difference
the bound
$$
 C\left(\|\mathcal F(X)-\mathcal F(X')\|_2+
                    \|\mathcal F(X')\|_2\|X-X'\|_\infty\right).
$$
Multiply by $\|T\|\le CL$ and use (4)–(5). Fix $a$ so
$C_4 a\le1/4$. The gradient norm at $X_0$ is at most $4\delta$
by (5). The minimum on the ball is interior by strong convexity,
unique there and within $6\delta$ of $X_0$. Denote it by $X_*$.
Equivalently take a minimum on the closed section
$\|X\|_2\le C_1a$, $\|\mathcal F(X)\|_2\le2\delta$ for the
reference selection and then the ball minimum. One can make the
selection measurable by successively minimizing coordinates on
the compact feasible sets. All estimates are uniform in this choice.

Set $X=X_*+gT\xi$ where $\xi$ uses real orthonormal curl coordinates.
The core $\|\xi\|_2\le C' L^2$ for any fixed $C'$ is contained in
the ball eventually since $g L^2/\delta\to0$. There,
$$
 \left|\frac{S(X)-S(X_*)}{g^2}
  -\tfrac12\langle \xi,\nabla_c^2 S(X_*)\xi\rangle\right|
               \le C g L\|\xi\|_2^3\le C''g L^7 .
$$
The change in the log of Haar density times $\bar W\omega$ from
$X_*$ throughout the ball is bounded by
$$
 C g\left[(1+\epsilon^{-17/8})L^3+M L\right]\|\xi\|_2 .
$$
Use (1), the smooth log Jacobian, the square root of the number
of links and (4) for the first term, and (3)–(4) for the second.
On the core this is bounded by
$C''g(L^{57/8}+L^7(1+\log L)^2)=o(1)$ because $g=\epsilon^{29/4}$.
All other orbit factors are constant in this section.

For a numerator inside the chart condition and smooth, its portion
outside the core lies inside the ball, with density relative to the
center at most $\exp(-\|\xi\|_2^2/4)$ by (6) and the log bound.
Restrict the denominator to the core. In dimension at most $12L^4$
the Gaussian there of precision $\nabla_c^2 S(X_*)$ has probability
at least $1/2$ for sufficiently large $C'$ by its second moment.
The ratio of the outer integral to this lower bound is at most
$e^{-cL^4}$, retaining $\exp(-C'^2 L^4/8)$ and integrating the
other half of the exponent, which costs only $\exp(C L^4)$
relative to the Gaussian integral.

If $h_i$ are the eigenvalues of $\nabla_c^2S(X_*)-1$, the squared
density of this centered Gaussian relative to the unit Gaussian
integrates to
$$
      \prod_{i\ {\rm eigenvalues}}\frac{1+h_i}{\sqrt{1+2h_i}}
          \le \exp(C\|\nabla_c^2 S(X_*)-1\|_{\rm HS}^2)\le C .
$$
Cauchy–Schwarz now bounds the conditional probability by
$$
                 C\sqrt p+e^{-cL^4}                                  \tag{7}
$$
if on the core the indicated numerator implies a unit Gaussian event
of probability at most $p$. Sections without an indicated completion
have zero numerator. After integrating the frozen coordinates this
estimate holds uniformly with all links outside the cube fixed.
Successive conditioning and §1 bound the original intersection by
$[2(C\sqrt p+e^{-cL^4})]^j$. The [trial-field test](wilson_orbit_dual_dec22.md)
supplies $p$ independently of all exterior and frozen data.
