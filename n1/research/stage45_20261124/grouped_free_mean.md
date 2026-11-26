# A fixed fermion radius for the actual grouped free Wilson block

24 November 2026. Author: GPT-6 Astra Pro, coordinating agent.
Human operator: Li Botao. [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).

This is a free, zero-mass reference theorem, uniform in the starting
blocking depth and the compatible finite volume. It keeps the complete
conditional covariance, scalar Pfaffian, source contacts and all
interaction degrees. It does not prove the corresponding estimate on
interacting or curved backgrounds.

The notation and conventions are those of
[the actual repeated free family](../stage35_20261124/sources/free_blocked_fermion_family.md),
[the normalized physical kernel](../stage30_20261124/wilson/exact_blocking.md)
and [the complete Gaussian integration norm](../stage35_followup_20261124/gauge/non_gaussian_majorana_interface.md).
In particular, $D_b$ is the actual free Dirac operator after a blocking
factor $b=3^j$; $G_b(p)=D_b(p)^{-1}$ where the latter exists.
The formulas below extend across its physical zero modes before use.

## 1. Compose the original kernel before estimating its mean

Group $k\ge1$ actual scale-three fermion kernels and put $L=3^k$.
Their coisometry is the complete box average $Q_L$, with coefficient
$L^{-2}$ at each of the $L^4$ fine sites in a centered cell. The contact
covariance, already fixed by exact composition, is

\[
 c_L=\frac{1-L^{-1}}2.
 \tag{1}
\]

For a coarse field $\chi$, the normalized composed kernel is

\[
 c_L^{6V_c}
 \exp\left[-\frac1{2c_L}
 (\chi-L^{-1/2}Q_L\lambda)^TC
 (\chi-L^{-1/2}Q_L\lambda)\right].
 \tag{2}
\]

Consequently the complete conditional covariance and mean are

\[
 \begin{aligned}
 &\left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)^{-1}C^{-1},\\
 &\frac{2\sqrt L}{L-1}
 \left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)^{-1}Q_L^\dagger\chi.
 \end{aligned}
 \tag{3}
\]

Where the physical inverses exist, the second operator also equals

\[
 L^{-1/2}G_b Q_L^\dagger D_{bL}.
 \tag{4}
\]

This follows by multiplying the exact covariance identity

\[
 D_{bL}^{-1}=c_L+L^{-1}Q_LG_bQ_L^\dagger.
 \tag{5}
\]

Equation (3), not a physical inverse at zero, defines the mean everywhere.

## 2. A complete conditional gap for every fixed grouping factor

The pinned free-family estimate gives

\[
 \operatorname{Re}D_b\ge\frac4{27\pi^2}
                    \sum_{\mu=0}^{3}(T_\mu-1)^\dagger(T_\mu-1).
 \tag{6}
\]

At $b=1$, the real Wilson part is one half of the same lattice
Laplacian, so (6) holds there as well.

In one complete $L^4$-site cell, the exact variance identity is

\[
 \sum_x\|\lambda_x\|^2-
       \left\|L^{-2}\sum_x\lambda_x\right\|^2
 =\frac1{2L^4}\sum_{x,y}\|\lambda_x-\lambda_y\|^2.
 \tag{7}
\]

Connect each ordered pair by its fixed coordinate-order path. Its length
is at most (4(L-1)). A fixed internal edge in one coordinate is traversed
by at most $L^5/2$ of these ordered paths: its exact count is
$2L^3(s+1)(L-s-1)$, with $0\le s\le L-2$. Apply Cauchy--Schwarz
along each path and sum all paths in (7). This proves

\[
 \|\lambda\|^2\le
 L(L-1)\sum_\mu\|(T_\mu-1)\lambda\|^2
                         +\|Q_L\lambda\|^2.
 \tag{8}
\]

Every field remains in (7)--(8). Adding the positive lift in (3) to (6)
and using (8) gives the full-space bound

\[
 \boxed{
 \operatorname{Re}\left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)
     \ge\frac4{27\pi^2L(L-1)},\qquad
 \left\|\left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)^{-1}\right\|
     \le\frac{27\pi^2L(L-1)}4.}
 \tag{9}
\]

The comparison of the two positive coefficients is valid because
$2/(L-1)\ge4/[27\pi^2L(L-1)]$. Periodizing (8) with the original
thermal sign or a flat unitary holonomy gives the same inequality.
This is a conditional fine gap; it is not a physical mass gap.

## 3. The exact Bloch mean at each fine site

Use the centered averaging factors $q_L(p_\mu,\ell_\mu)$ from the pinned
free-family note. Each alias coordinate runs over
$-(L-1)/2,\ldots,(L-1)/2$. If $r$ is a site in the centered fine cell,
Fourier inversion within that cell writes (4) as the full spinor matrix

\[
 L^{-5/2}\sum_{\ell}
 e^{i(p+2\pi\ell)\cdot r/L}
 \left[\prod_{\mu=0}^{3}q_L(p_\mu,\ell_\mu)\right]
 G_b\left(\frac{p+2\pi\ell}{L}\right)D_{bL}(p).
 \tag{10}
\]

The factor $L^{-2}$ comes from the unitary four-dimensional within-cell
Fourier transform; $L^{-1/2}$ is the physical fermion dilation.
No alias has been removed from this formula. Color is the full adjoint
identity; its gauge-frame rotations will be included in the final
scalar-entry bound.

Keep the already established constants

\[
 \delta=\frac1{2^{18}\pi^2},\qquad
 \sigma=\frac\delta8=\frac1{2^{21}\pi^2}.
 \tag{11}
\]

All estimates below hold for centered real $p$ and a complex shift
$i\eta$ with $\|\eta\|_1<\delta$. The coarse operator obeys
$\|D_{bL}(p+i\eta)\|<4$, since $bL\ge3$.

For any nonzero alias, the real fine momentum has norm at least
$\pi\max_\mu|\ell_\mu|/L$. In the original $b$-alias representation
of $G_b$, every real Wilson inverse has bound
$\pi b/(2|q|)$, where $q=(p+2\pi\ell)/L$. Its imaginary perturbation
has norm at most $2\|\eta\|_1/(bL)$. The product is at most
$\|\eta\|_1/\max_\mu|\ell_\mu|<1/2$.
Neumann inversion and the complete weight identity
$\sum|w_b(q+i\eta/L,\cdot)|\le e^{\|\eta\|_1/L}<2$
therefore give

\[
 \left\|G_b\left(\frac{p+2\pi\ell+i\eta}{L}\right)\right\|
 \le\frac12+\frac{2L}{\max_\mu|\ell_\mu|}
 \le\frac{5L}{2\max_\mu|\ell_\mu|}.
 \tag{12}
\]

This argument also covers $b=1$, for which the contact is zero.

The elementary sine formula for the centered average is

\[
 q_L(z,\ell)=
       \frac{(-1)^\ell\sin(z/2)}{L\sin((z+2\pi\ell)/(2L))}.
 \tag{13}
\]

At a removable zero use its finite exponential sum. Since
$|\operatorname{Re}(z+2\pi\ell)|\le\pi L$, the denominator for
$\ell\ne0$ has modulus at least
$|\operatorname{Re}(z+2\pi\ell)|/\pi\ge|\ell|$.
The numerator is at most two. For $\ell=0$ the finite sum is at most
$e^{|\operatorname{Im}z|/2}<2$. Thus, in all cases,

\[
 |q_L(z,\ell)|\le\frac4{1+|\ell|},\qquad
 \left|e^{i(p+2\pi\ell+i\eta)\cdot r/L}\right|<2.
 \tag{14}
\]

## 4. Sum every nonzero alias without a power or logarithmic loss

The required positive series over all of $\mathbb Z^4\setminus\{0\}$
has an elementary finite bound:

\[
 \begin{aligned}
 &\sum_{\ell\ne0}
 \frac1{\max_\mu|\ell_\mu|\prod_\mu(1+|\ell_\mu|)}\\
 &\quad\le8\sum_{n=1}^{\infty}\frac1{n(n+1)}
       \left(1+2\sum_{s=1}^{n}\frac1{s+1}\right)^3\\
 &\quad\le8\int_1^{\infty}
                  \frac{(3+2\log x)^3}{x^2}\,dx\\
 &\quad=8(27+54+72+48)=1608.
 \end{aligned}
 \tag{15}
\]

The first inequality chooses one coordinate attaining the maximum and
its sign, so its overcount is harmless. For the second,
$\sum_{s=1}^{n}(s+1)^{-1}\le\log(n+1)$,
$\log(n+1)\le1+\log x$ for $x\in[n,n+1]$, and
$\int_n^{n+1}x^{-2}dx=1/[n(n+1)]$.
The four final integrals are the exact exponential moments of orders
zero, one, two and three.

Using (12), (14), $\|D_{bL}\|<4$, and (15), the sum of all nonzero
alias terms in (10), before its $L^{-5/2}$ prefactor, is at most

\[
 2\cdot4^4\cdot\frac52\cdot4\cdot1608\,L
                       =8232960\,L.
 \tag{16}
\]

## 5. Cancel the common physical pole before taking a norm

If $\|\operatorname{Re}p\|_1<1/16$, then
$\|p+i\eta\|_1<1/8$. In precisely the notation of the pinned free
family, the exact formulas are

\[
 \begin{aligned}
 G_b(p/L)&=E_b(p/L)+Lw_b(p/L,0)A_{bL}(p)^{-1},\\
 D_{bL}(p)&=A_{bL}(p)
      [w_{bL}(p,0)+E_{bL}(p)A_{bL}(p)]^{-1}.
 \end{aligned}
 \tag{17}
\]

The order of the two matrix factors matters. Multiplication in the order
in (10) gives the holomorphic identity

\[
 \begin{aligned}
 G_b(p/L)D_{bL}(p)
 &=E_b(p/L)D_{bL}(p)\\
 &\quad+Lw_b(p/L,0)
    [w_{bL}(p,0)+E_{bL}(p)A_{bL}(p)]^{-1}.
 \end{aligned}
 \tag{18}
\]

Every nonzero alias remains in each $E$. The bracket is invertible
through every zero of $A_{bL}$, because its distance from the identity
is at most $65/161<1/2$. The bounds
$\|E_b\|<2$, $\|D_{bL}\|<1$, $|w_b|<2$ and a bracket inverse
bound of two give $2+4L\le6L$ in (18). The phase and the complete
zero-alias $q_L$ product each cost less than two. The entire zero-alias
term is therefore at most (24L).

If instead $\|\operatorname{Re}p\|_1\ge1/16$, its Euclidean norm is
at least (1/32). The same original-Wilson Neumann estimate gives

\[
 \|G_b((p+i\eta)/L)\|\le\frac12+64\pi L.
 \tag{19}
\]

Its Neumann parameter is at most $32\pi\delta<1/2$.
Including the coarse factor, phase and zero-alias product bounds the
term by $8+1024\pi L\le4112L$, using $\pi<4$.

Equations (16)--(19) prove that the complete mean in (10) is holomorphic
in the same fixed coarse momentum tube and has bound

\[
 \boxed{\|(10)\|\le(8232960+4112)L^{-3/2}
                           <2^{23}L^{-3/2}.}
 \tag{20}
\]

The complete alias sum is $2\pi$-periodic: shifting a coordinate of
$p$ permutes the aliases, and a wrap contributes only the integer
fine-site Fourier period. Thus Fourier contour shifts are legitimate.

## 6. A small weighted row bound at one fixed grouping factor

Shift the four contours by signed imaginary increments of magnitude
$\sigma$. They stay inside (11). For a fine site (Ln+r) and coarse
site $y$, the full mean kernel in (3) satisfies

\[
 \left\|\left[\frac{2\sqrt L}{L-1}
       \left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)^{-1}
                              Q_L^\dagger\right](Ln+r,y)\right\|
 \le2^{23}L^{-3/2}e^{-\sigma|n-y|_1}.
 \tag{21}
\]

Retain the existing lattice sum $S_0(q)=((1+q)/(1-q))^4$. Summing the
operator-norm blocks with weight $e^{\sigma|n-y|_1/2}$, and then
converting to the complete scalar-entry row norm, costs at most twelve:

\[
 \boxed{\text{weighted scalar-entry row sum of (3)}
      \le12\cdot2^{23}L^{-3/2}S_0(e^{-\sigma/2}).}
 \tag{22}
\]

The twelve includes all spinor and adjoint color coordinates and permits
arbitrary unitary changes of the compact flat gauge frames. Periodizing
the entire kernel with every winding and its original thermal sign only
reduces the positive cover majorant.

A completely explicit fixed choice is

\[
                         \boxed{L=3^{64}.}
 \tag{23}
\]

Indeed $1-e^{-x}\ge x/2$ for $0\le x\le1$, and therefore

\[
 S_0(e^{-\sigma/2})\le(8/\sigma)^4
            =2^{96}\pi^8<2^{112}.
 \tag{24}
\]

Since $3^{64}>2^{96}$, (22) is strictly less than

\[
        12\cdot2^{23}\cdot2^{-144}\cdot2^{112}
                   =\frac3{128}<\frac1{32}.
 \tag{25}
\]

No usefulness of this large numerical constant is claimed. Its purpose
is to exhibit one finite grouping, fixed before the cutoff, depth or
volume, for which the actual mean is contractive in a local coefficient
row norm. A constant-field check gives exactly $L^{-3/2}$, consistent
with (21); an inverse-operator bound alone misses this factor.

## 7. One fermion radius and every original Gaussian source

Use the canonical exterior coefficient norm of the complete Majorana
integration note. Its normalized Gaussian bound is the
Pfaffian Gram inequality applied to the whole residual covariance;
individual Wick pairings are not summed. By (9) its row Gram cost is
$\sqrt{27\pi^2L(L-1)/4}$.

Let $F$ be any finite list of original source rows, with the odd sources
placed on the left. Keep their positive radii $\rho_i$, satisfying

\[
           \sum_i\rho_i\|F_i\|_2
                     \le\frac2{27\pi^2L(L-1)}.
 \tag{26}
\]

The source part of the conditional mean in each fine field row has norm
at most one half by (9). Set the same input and output fermion radius to

\[
        h=1+2\sqrt{\frac{27\pi^2L(L-1)}4}.
 \tag{27}
\]

Equations (22)--(27) give, without a degree restriction,

\[
 \frac h{32}+\sqrt{\frac{27\pi^2L(L-1)}4}+\frac12
                    =\frac{17h}{32}<h.
 \tag{28}
\]

For every complete polynomial interaction $V$, Gaussian completion is
the exact identity

\[
 \begin{aligned}
 &\int d_C\lambda\,(2)\,
       e^{-\lambda^TCD_b\lambda/2+\eta^TF\lambda+V(\lambda)}\\
 &=c_L^{6V_c}
   \frac{\operatorname{Pf}\!\left[C\left(D_b+
                  \frac2{L-1}Q_L^\dagger Q_L\right)\right]}
        {\operatorname{Pf}C}
   \exp\left[-\frac12\chi^TCD_{bL}\chi\right.\\
 &\qquad+\frac{2\sqrt L}{L-1}\eta^TF
       \left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)^{-1}
           Q_L^\dagger\chi\\
 &\qquad\left.-\frac12\eta^TF
       \left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)^{-1}
                   C^{-1}F^T\eta\right]\\
 &\qquad\times\int d\mu(\xi)\,
    \exp V\left(\xi+
       \frac{2\sqrt L}{L-1}
       \left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)^{-1}
          Q_L^\dagger\chi
       -\left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)^{-1}
          C^{-1}F^T\eta\right).
 \end{aligned}
 \tag{29}
\]

Here $d\mu$ is the normalized complete conditional Gaussian with the
covariance in (3); this is the integration measure from the cited
Gaussian identity, with its displayed covariance. The scalar factor and
both source terms in (29) are retained outside the interaction average.
The minus sign is the fixed left-source convention. Equation (28) controls
the polynomial integration operator at the same $h$, including its
scalar coefficient and every induced fermion degree. A connected-logarithm
estimate still needs its own interaction smallness and support budgets.

This fixed-radius conclusion uses the canonical coefficient norm, with
the compact frame supremum prescribed in the cited note. It is not an
operator-norm contraction on arbitrary Hilbert spinor rows: the latter
norm has a different volume normalization. The canonical output bound
does dominate the C10 projective exterior norm at the same radius, as
proved in the existing norm comparison. No reverse comparison is used.

## 8. Exact scope of the new result

The proof resolves the free reference's fixed fermion-radius mismatch
after one explicitly fixed grouping. It does not change the physical
regulator, discard a mode, replace a generated interaction by a quadratic,
or infer a physical inverse bound from the conditional gap.

The following remain unproved here: the mean estimate on actual curved
stationary histories, a uniform joint support budget for all nonlinear
grouped output activities, the full physical source norm at critical
mass, the interacting mass trajectory, and membership of actual outputs
in the next C12/C13 input class. They cannot be obtained by invoking (28)
alone. In particular (26) is a finite source-radius statement, not a
physical-resolution current renormalization theorem. This note adds no
milestone completion credit.
