# The time transfer in a joint thermal and spatial limit

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.5, B09, C18, D07.2–D12.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [odd (1)–(4)](wilson_zero_volume_odd_dec24.md)
and [slice §§1–2](wilson_zero_volume_slice_dec24.md)
through **a60f5f0fdb6fc1d4d828dc00ed43164564ee5278**.
Fix the spacing of the target and $0\le m\le1/2592$.
Use any common limit of the $N^4$ link laws of infinite §1.
In particular neither the temperature nor the spatial size
is sent to its limit ahead of the other.

## 1. Ratio moments on the neutral Hilbert space

Use $\mathcal T$ on the physical space in odd §2 and the
[Schatten normalization](wilson_thermal_contacts_dec19.md),
blob **ad0040ffcc2d3a5a9f6e7eed54b2558fb9e373cc**.
In this note write
$$
       \tau=Z_1^{1/N},\qquad G=B^{1/2}K^{1/2}/\sqrt\tau,\qquad
       V=GG^\dagger=\mathcal T/\tau .
$$
Thus $\operatorname{Tr}V^N=1$, $\|G\|_{2N}=1$, with Schatten
exponents as subscripts. This is the original thermal
denominator. The operator $V$ is positive and injective at
each finite spatial volume. Write an ordered physical word as
$$
      X=A_0 V^{n_1} A_1\cdots V^{n_k} A_k,\qquad
      d_X=\sum_{i\ {\rm gaps}}n_i,\qquad
      w_X=X V^{N/2-d_X}.
$$
Here $n_i\ge1$ are fixed integer gaps, with products at a
common time combined as in slice §2. Leading gaps are
allowed by choosing $A_0=1$. The vacuum uses just the identity.
First take local operators or the uniformly approximable
images of slice §1. The vector $w_X$ is Hilbert–Schmidt
for large $N$, with norm bounded by the product of the
insertion norms, by Schatten Hölder.

On Hilbert–Schmidt matrices use the positive selfadjoint
ratio operator which multiplies entry $i,j$ in a $V$
eigenbasis by $r=v_i/v_j$, with $v_i,v_j$ the respective
positive eigenvalues. Write this operator as $\mathcal R$.
It need not be bounded. For any fixed nonnegative integer $l$
and sufficiently large $N$,
$$
        \mathcal R^l w_X= V^l X V^{N/2-d_X-l},
    \qquad
        \langle w_Y,\mathcal R^l w_X\rangle
          =\operatorname{Tr}Y^\dagger V^l X V^{N-d_X-d_Y-l}.       \tag{1}
$$
In fact the first expression has bounded Hilbert–Schmidt
norm by the same Hölder calculation, so the entry identity
also verifies the domain. The second equality is cyclicity.
The right side is the original ordered trace with reflected
word $Y$ and gap $l$. Its limit is fixed by slice §2.

Use the limiting $l=0$ form on word vectors, quotient by
its kernel and complete. It is positive since it is a limit
of squared Hilbert–Schmidt norms. Left multiplication by a
physical slice operator has norm no greater than the operator
norm and adjoint the given adjoint. It therefore defines a
unital representation. Prepending one time step gives a
symmetric nonnegative operator on the words by (1).
To see it is a contraction take a fixed finite sum $w$ of the
$w_X$. Its norms $\|\mathcal R^l w\|_2$ are bounded by a
constant independent of $l$ for all $N$ large relative to $l$.
The constant is the sum of the separate product bounds times
the moduli of the coefficients. For any integer $k>1$ the
spectral measure gives
$$
   \|\mathcal R w\|_2
      \le \|w\|_2^{1-1/k}\|\mathcal R^k w\|_2^{1/k} .
$$
First take the sequence limit for fixed $k$, then $k$ to
infinity. This proves contractivity including on null vectors.
Write $V_\infty$ for the extended positive selfadjoint
contraction. The vacuum is fixed and has norm one.

For any such sum the finite measures of $\mathcal R$ on
$[0,\infty)$ converge weakly to the spectral measure of
$V_\infty$ on the corresponding vector. Indeed bounded second
moments give tightness, higher moments give uniform
integrability of every lower power, and (1) identifies all
moments. Their common upper bound on nonnegative integers
forces support on $[0,1]$ in any limit, where polynomial
density gives uniqueness. This argument also applies to
vectors approximated uniformly in the product bounds.

## 2. No atom at zero

We show that high electric spins cannot create a kernel
of the limiting transfer. This step uses the full thermal
weights on the same subsequence. For a spatial bond $e$
let $P_{e,j}$ project on doubled electric spin $j$ there.
With the one-link kinetic coefficients
$\lambda_j=2e^{-\beta} I_{j+1}(\beta)/\beta$ in terms of
the modified Bessel function, one has
$$
             \|G P_{e,j}\|_{2N}
                   \le (j+1)^{1+1/N}\sqrt{\lambda_j/\lambda_0}.     \tag{2}
$$
Here $\lambda_0$ in (2) is the **one-link** coefficient.
Apply [the exact compression (2)](wilson_static_electric_dec20.md),
blob **e080d072a2c3aa079791cfacca64f0b786e923e4**,
adding spin $j/2$ at the two ends of $e$. Only the kernel
identity is used. The output spin zero term for input $j$
has multiplier $\lambda_0/((j+1)^2\lambda_j)$, with all
other multipliers nonnegative. The compression has Schatten
$N$ norm at most $(j+1)^{2/N}$ by odd (4) since the static
dimension is $(j+1)^2$. Take the positive order bound on
$G P_{e,j} G^\dagger$ and square root to get (2). At fixed
$\beta$ the right side is summable against every polynomial
in $j$, uniformly in $N$, by the Bessel series.

For any invariant finite polynomial $D$ in spatial links
and canonical fermion operators, put
$$
          A_D=B^{1/2}D B^{-1/2},\qquad
          \left\| (K^{-1/2}D K^{1/2})G^\dagger\right\|_{2N}
                                  \le C_{D,\beta}.                  \tag{3}
$$
Here $D$ denotes a slice polynomial only. For the inequality
use the harmonic argument of [infinite time (40)](../wilson_physical_flux_current/infinite_volume_time.md).
Let $P_j$ project to maximum input label $j$ on its fixed
finite link support. The norm of
$K^{-1/2}D K^{1/2}P_j$ is at most $C_{D,\beta}(1+j)^{b_D}$.
Indeed each link spin changes by a bounded amount by
Clebsch–Gordan, and each adjacent ratio of multipliers is
bounded in both directions by $C_\beta(1+j)$ on these inputs,
by [the adjacent bounds (2)](wilson_forest_kinetic_dec19.md),
blob **a1f4b71bf75d84de6807befa36404684b9e60225**.
For fixed shifts different input tuples have orthogonal
output tuples. All other kinetic factors cancel. For
$P_j G^\dagger$ sum (2) over the finitely many choices of
a bond attaining the maximum, splitting ties disjointly.
This proves (3) by summation. The inverse domain follows by
taking the norm limit of these partial preimages and applying
bounded $K^{1/2}$. For no link support the kinetic factors
commute with $D$.

The operators $A_D$ approximate every fixed local physical
operator in norm uniformly in large boxes, as in infinite
time (42). Explicitly inverse conjugate each canonical row
by $F^{1/2}$ and approximate its one-particle coefficients by
finite-range polynomials as in slice §1. Conjugate forward,
with the row error bounded by the uniform norm of $S^{1/2}$
times the one-particle error. The scalar $v$ cancels.
Telescope at fixed degree and average over the endpoint
gauge groups. This proves the assertion without any bound
on a many-body condition number. It also shows $A_D$ itself
has a uniform local norm approximation.

Write a word with its first operator replaced by $A_D$ as
$X=A_D V^k Y$, $k\ge1$. For a single insertion use $Y=1$
and take one step from the final power into this expression,
which leaves $w_X$ unchanged. In the polar decomposition
$G=V^{1/2}U$, $U$ is unitary since both $G$ and $G^\dagger$
are injective. Then
$$
 \boxed{\displaystyle
 \mathcal R^{-1/2} w_X
     = U(K^{-1/2}D K^{1/2})G^\dagger
          V^{k-1}Y V^{N/2-k-d_Y+1/2},
      \qquad
      \|\mathcal R^{-1/2} w_X\|_2\le C_{D,\beta,Y}.}                 \tag{4}
$$
In fact $A_D V=G(K^{-1/2}D K^{1/2})G^\dagger$ by (3).
Check the entry formula by multiplying on the left by
$V^{1/2}$, and apply Schatten Hölder. The reciprocal
exponents sum to
$$
     \frac{1/2+(k-1)+d_Y+(N/2-k-d_Y+1/2)}{N}=\frac12 .
$$
Thus the right side belongs to the required space even
though the inverse power of the ratio is unbounded.

On $r\le t$ the squared norm of the projected vector in
(4) is at most $C_{D,\beta,Y}^2t$. Use continuous cutoffs
equal to one at zero, supported in $[0,t]$, in the weak
convergence of §1. The limiting atom at zero is absent.
These vectors span a dense subspace by the uniform first
insertion approximation and the product bound.
The spectral projection of $V_\infty$ on zero vanishes.

## 3. The odd spectrum is nonempty and separated

The even and odd word spaces are orthogonal by the trace
and are preserved by time transfer. For an odd word of
length $d_X$ and $n\ge0$ fixed, (1) gives
$$
 \begin{aligned}
   \langle w_X,\mathcal R^n w_X\rangle
     &=\|V^{n/2}X V^{N/2-d_X-n/2}\|_2^2\\
     &\le \left(\prod_{i\ {\rm insertions}}\|A_i\|^2\right)
            \left(p_-^{n/N}+p_-^{1-(2d_X+n)/N}\right).
 \end{aligned}                                                     \tag{5}
$$
Indeed separate the even and odd input columns. For an
even input the output is odd. Restrict the leftmost power
to odd parity in Hölder, costing $p_-^{n/(2N)}$ before
squaring. For odd input restrict the rightmost power in the
same way. On these cubes odd (1) gives
$\limsup p_-^{1/N}\le e^{-c(m+1/\beta)}$. Therefore the
limiting moments on every odd word are at most a fixed
word constant times $e^{-cn(m+1/\beta)}$ for **all** $n$.
By the spectral theorem their spectral projections above
$e^{-c(m+1/\beta)}$ vanish. Extend by linearity and density.

The odd unitary of odd §2 creates a unit vector. In fact a
local original source also has positive total spectral
weight. Use a lower row in a fixed spin contracted with
the real vector $\boldsymbol q_f$ of an elementary spatial
plaquette at its base site. This is a continuous invariant
insertion. Let $A$ be its image. The vacuum expectations of
$A^\dagger A$ and $AA^\dagger$ sum to at least
$\mathbb E_{\mathbb P}|\boldsymbol q_f|^2/(7+m)>0$ by
slice (1) and the density bound of infinite §1, since
$\boldsymbol q_f=0$ is Haar null. One of $A,A^\dagger$
creates a nonzero odd vector. Its one-step expectation is
strictly positive by injectivity, so separated original
Grassmann insertions already detect this sector.

With the original temporal spacing $a_t$ the spectral theorem
now gives on the entire reconstructed space
$$
 \boxed{\displaystyle
      H=-a_t^{-1}\log V_\infty,\qquad H\ge0,\qquad
      H|_{\rm odd}\ge c(m+1/\beta)/a_t .}                          \tag{6}
$$
The logarithm has its square-integrable spectral domain,
dense by truncation away from zero. The vacuum is fixed.
For every positive integer $k$, time-translated words form
a common core for $H^k$. Indeed
$\|H^k V_\infty\|\le(k/(e a_t))^k$ and truncation to a bounded
energy interval allows inversion of $V_\infty$ there.
Approximate the preimage in norm by words, then apply this
bound in graph norm. There is no estimate here on the even
spectrum above the vacuum or on a renormalized supercharge.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
