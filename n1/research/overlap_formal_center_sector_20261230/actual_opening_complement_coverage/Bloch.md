# The four-AP resonance with alternating noncommuting links

Issue [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
D11 adjoint overlap. Human operator Renko6626. OpenAI Codex,
subagent /root/flat. Source main 2132234d97c878a75827fbc268fe8642d228f42d,
[four AP signs and gap](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md#L19-L65),
[corrected density and spectral conventions](../../overlap_d11_nonexact_center_flux_20261226/anchors.md#L3-L80)
and [D11 source normalization](../../overlap_d11_nonexact_center_flux_20261226/sources.md#L176-L207).
For the flat comparison use actual_one_link_opening_coverage/Flat.md
(F1)–(F5), local commit f307b2962259547cec44d6081b84733c9f452b2d,
blob 175ad71ca941b0582ab364693e20408a715956c4. The estimates below
are finite matrix arguments, followed by a limit of **field values**.

## 1. Actual stencil and the two-wave block

Use even equal sides $N$, $V=N^4$, $B=0$, four fermion AP signs,
periodic fundamental links and one adjoint Majorana field. Fix $A_0>0$.
With Pauli matrices $\boldsymbol\sigma$ put
$$
 \begin{aligned}
 \eta(x)&=(-1)^{\sum x_\mu},\quad
 (A_1,A_2,A_3,A_4)=A_0(0,e_1,e_2,e_3),\\
 \epsilon&=\beta^{-1/2},\quad \theta=\beta^{-1/3},\quad
 \alpha_\mu=(\pi+\theta)/N,\qquad
 U_\mu(x)=\exp[-i\eta(x)\epsilon A_\mu\cdot\boldsymbol\sigma/2]
              \exp[-i\alpha_\mu\sigma_3/2].
 \end{aligned}                                                     \tag{B1}
$$
Take $N,\beta$ sufficiently large with constants allowed to depend on
$A_0$. The reference $F$ sets only the alternating factor to identity.
Each link differs from $F$ by chord at most $A_0\epsilon/2$, so every
plaquette has chord at most $2A_0\epsilon$. This lies in the strict
positive collar eventually. The homotopy scaling the first exponent
keeps index zero by the Wilson gap and the flat symbol. We keep
$g_0=\prod_f W_\beta(U_f)$ in the original Haar law. Neither the
checkerboard sign nor the holonomy introduces any background face flux.

Let $J(a)v=a\times v$, $X=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$,
$Z=\operatorname{diag}(1,-1)$ on a wave pair. For AP momenta
$p_\mu=(2k_\mu+1)\pi/N$, multiplication by $\eta$ swaps the waves
$p,p+\boldsymbol\pi$, $\boldsymbol\pi=(\pi,\pi,\pi,\pi)$.
They form a two-element orbit on the momentum torus. In the convention
of forward transport from $x+\hat\mu$ back to $x$ the shift is
$$
 T_\mu=e^{ip_\mu}\exp[\epsilon X\otimes J(A_\mu)]
                 (Z\otimes \exp[\alpha_\mu J(e_3)]) .             \tag{B2}
$$
The order in (B2) follows from the order of the two fundamental factors.
The opposite hop is the full adjoint. The Wilson and overlap blocks on
spin times this six-dimensional space are
$$
 A=3I-\sum_\mu\frac{T_\mu+T_\mu^\dagger}{2}
        +\sum_\mu\gamma_\mu\frac{T_\mu-T_\mu^\dagger}{2},
 \qquad D=\tfrac12(I+A(A^\dagger A)^{-1/2}).
 \tag{B3}
$$
Here and below tensor identities on spectator spaces are implicit.
This is the polar form of the mass-one Wilson sign, with the half
factor retained. $D$ is normal. The 24-dimensional formula makes
sense with independent real $p,\alpha,\epsilon$ and is smooth with
bounded derivatives on compact parameter sets for small $\epsilon$.
Indeed at $\epsilon=0$ each flat Wilson singular value is at least
one for arbitrary shifts, and the perturbation has norm $O(|\epsilon|)$
uniformly. Thus the matrix square root used here stays gapped.

## 2. The protected dispersion estimate

At the auxiliary symbol point $p=\alpha=0$, every $T_\mu$ is a
Hermitian involution for every $\epsilon$. This follows from
$ZXZ=-X$. Consequently $A=3I-\sum T_\mu$ is Hermitian and spin
independent. At $\epsilon=0$ its eigenvalues are $-1,7$, twelve
times each. At small $\epsilon$ the inertia persists and $D$ is
exactly the projection onto the positive space. The twelve soft
directions therefore vanish identically there. This point is used
for interpolation of the symbol and is not a momentum of the AP grid.

Write $P$ for the first wave, with all spins and colors. For $p,\alpha$
near zero and $\epsilon$ small let $P_\epsilon$ be the spectral
projection of $D^\dagger D$ for $[0,1/4)$, of rank twelve. By shrinking
one fixed neighborhood the other eigenvalues stay above $3/4$.
At $\epsilon=0$ this projection equals $P$ throughout the neighborhood.
Use the smooth isometry from $P$ onto $P_\epsilon$
$$
 W_\epsilon=P_\epsilon P(PP_\epsilon P|_P)^{-1/2},\qquad
 D_{\rm lo}(\epsilon,p,\alpha)=W_\epsilon^\dagger D W_\epsilon .
$$
Analogously identify the complements to form $D_{\rm hi}$. Both
projections reduce $D$. Conjugation by $Z$ changes $\epsilon$ to
$-\epsilon$ in (B2) and is $+I$ on $P$, $-I$ on its complement.
Thus the identified blocks are even in $\epsilon$ (the two possible
minus signs in a compression cancel). At $p=\alpha=0$ these blocks
are identically zero and identity respectively. Taylor's formula
with bounded mixed derivatives gives for either block $d$
$$
 \|d(\epsilon,p,\alpha)-d(0,p,\alpha)\|
 \le C\epsilon^2(|p|+|\alpha|).                                    \tag{B4}
$$
Indeed its second $\epsilon$ derivative vanishes at $p=\alpha=0$
for each intermediate $\epsilon$, so the mean value estimate in
$(p,\alpha)$ applies inside the integral remainder. This cancellation
is important for detunings much smaller than a single link variation.

## 3. Counting and inverse estimates

Use torus distances, choosing the wave nearest zero first in every
pair. For $|p|\le\delta$ small and fixed use (B4). Outside this region
both flat wave momenta stay separated from zero, and all heights are
bounded below by a positive constant by the flat gap and continuity.
For any low first wave, $|p|\ge 2\pi/N$ and $|\alpha|=O(1/N)$.
At $\epsilon=0$ the first-wave squared heights are
$G(p),G(p+\alpha),G(p-\alpha)$ with spin multiplicity four,
where $G$ is the symbol of Flat (F1). Exactly two AP first waves
$p=\pm\boldsymbol\pi/N$ have one charge within distance $2\theta/N$
of zero. They belong to distinct orbits for $N>2$. The two charged
slots meant here are four-spin blocks. Every other flat first-wave
height is at least $c|p|$. Indeed its momentum distance is at least
$(2\pi-\theta)/N$ in the charged case, at least $2\pi/N$ in the
neutral case, and controls $|p|$ by the triangle inequality.

Let $\sigma_i$ be the ordered singular values **once per skew pair**
and $H_j=\prod_{i>j}\sigma_i$. The singular-value perturbation
inequality in each identified block and Flat (F2) imply
$$
 \begin{aligned}
 \sigma_i(U)&=s_F+O(\epsilon^2/N)
 =\frac{\theta}{N}\left(1+O(\beta^{-2/3})\right),\quad 1\le i\le4,\\
 s_F&=\frac{\theta}{N}\left(1+O(\theta^2/N^2)\right),\qquad
 \sigma_5(U)\ge c/N .
 \end{aligned}                                                     \tag{B5}
$$
In general the first four skew slots need not all coincide. The two
quartet multiplicities apply by the original conjugate-pair symmetry.
The leading coefficient $c_0=\operatorname{Pf}(CD)=H_0$ uses
$C=\mathrm{spinJ}^{-1}\Gamma$, positive exponent in site, spin,
color order and $\operatorname{Pf}C=1$. For $j=0,1,2,3$,
$$
 H_j(U)=(\theta/N)^{4-j}H_4(U)(1+O(\beta^{-2/3})).                 \tag{B6}
$$
These are scalar products for the original vacuum and ordered
deletions. D11 (16) still requires all signed minors and any zero
saturations on the same field.

Let $P_s$ project onto the eight soft complex slots and
$T=D^{-1}(1-P_s)$ with inversion on the complement alone. Then
$$
 \|(P_s)_{xx}\|_{\rm tr}\le16/V,\qquad
 \|T\|_{2\to\infty}+\|T\|_{1\to2}\le C,\qquad \|T\|\le CN .       \tag{B7}
$$
Use Euclidean site norms. Evaluation of any one normalized pair of
waves costs at most $\sqrt{2/V}$ by Fourier orthogonality, proving
the diagonal bound in a basis respecting the blocks. For $T$ the
block norms are at most $C/|p|$ also on the two exceptional blocks
after removal. There are at most $C l^3$ AP momenta with
$l/N\le |p|<(l+1)/N$ by disjoint mesh cubes in a thickened shell.
Thus $V^{-1}\sum_p |p|^{-2}\le C$. Cauchy–Schwarz in the block
expansion gives the first operator bound and duality gives the other,
since $T^\dagger$ has the same block estimates. The same two site
bounds hold with $D-\zeta$ restricted and inverted on the hard
space for $|\zeta|\le c/(2N)$, by normality.

## 4. The hard determinant density

With $p_{\rm AP}$ the field value at identity links one has
$$
 \log\frac{H_4(U)}{H_4(F)}=O(V/\beta),\qquad
 H_4(U)=N^4 p_{\rm AP}\exp\!\left(O(1+V/\beta)\right).
 \tag{B8}
$$
In the low region each retained height changes by a relative
$O(\epsilon^2)$ by (B4), since its reference value is at least
$c|p|$. In the other blocks use the smooth even function
$f(\epsilon,p,\alpha)=\log|\det_{\mathbb C}D(\epsilon,p,\alpha)|$.
It changes by $O(\epsilon^2)$ uniformly there. Summing, counting
each wave orbit once and halving for the Pfaffian gives the first
assertion. Flat (F4) gives the second. Since $p_{\rm AP}\ge e^{-CV}$
by the same shell sum applied to (F1) and $-\log x\le x^{-2}$ on
$(0,1]$, this gives $-CV\le\log H_4(U)\le0$.

The logarithmic correction in (B8) admits an integral limit
as $N,\beta\to\infty$.
$$
 \frac{\beta}{V}\log\frac{H_4(U)}{H_4(F)}
 \longrightarrow
 \frac1{8(2\pi)^4}\int_{\mathbb T^4}
        \partial_\epsilon^2 f(0,p,0)\,d^4p .                       \tag{B9}
$$
Remove the two exceptional orbits entirely at cost $O(1/V)$ on the
left by the retained-height comparison. For the others the log
difference divided by $\epsilon^2$ stays bounded by the same argument.
Away from $p=0,\boldsymbol\pi$ it converges uniformly on compact sets
to half the indicated derivative. The limiting derivative is bounded
even toward those punctures by (B4) at $\alpha=0$, with the nearer
wave first. The grid fraction in fixed small balls of radius $r$
around the punctures is $O((r+N^{-1})^4)$, so the Riemann sums
converge by first excluding the balls. The determinant is unchanged
on swapping the paired waves. Besides the Taylor factor $1/2$ there
is one factor $1/2$ for summing both wave labels and another for the
one Majorana field. No sign of this limiting correction is assumed.
Neither (B8) nor (B9) asserts prevalence under the integrated law.

## 5. An integer certificate on actual links

Run `python3 -I -B bloch_checks.py` with NumPy. The script uses
Python integers in object arrays and rational arithmetic. At the
auxiliary origin it tests a noncommuting family with
$\epsilon A_0=2\arctan(1/8)$, verifying the involutions and three
negative wave-color directions before the spin factor.

The second test takes (B1) at $N=4$, $A_0=1$, $\beta=8^6$.
Here $\theta=1/64$, $\epsilon=1/512$. The face bound $1/256$
is strictly below $1/120$, so the Wilson singular values lie in
$[1/\sqrt2,7]$ by the gap and the complementary hopping projections.
The script builds the full block (B3) at $p=\boldsymbol\pi/4$.
The opposite block has the same singular values by complex conjugation
followed by conjugation in spin by $\gamma_1\gamma_3\gamma_4$
(only $\gamma_2$ is imaginary in this Clifford representation).

Here are error bounds for the integer certificate. Use scale
$L=2^{140}$. The sine and cosine polynomials through degree 19
at $1/256$ and $1/512$ cost less than $2/L$ including rounding,
by Taylor's theorem. The integer square root for $1/\sqrt2$ costs
less than $1/L$. The shifted rotation entries cost at most $10/L$
by the addition formulas. In each staggered rotation the even part
is $I+(1-\cos\epsilon)J^2$ and the odd part is $\sin\epsilon J$
for each nonzero unit generator $J$. The zero generator is unchanged.
Thus each of the six summands in the real or imaginary shift entry
(product of one staggered entry, one shifted entry and $1/\sqrt2$)
costs at most $32/L$ by telescoping. After flooring the sum the
entry error is below $200/L$. The signed permutation spin factors,
four directions, division by 16 in the doubled stencil and final
flooring give operator error at most $2^{-120}$ in $A/8$
(use 24 times the largest absolute complex entry error).

For $M_0=A/8$ iterate $M\mapsto M(3I-M^\dagger M)/2$ fourteen
times. Exact singular values stay in $(0,1]$, with polar factor
unchanged. Their squared deficits $e$ update to $e^2(3+e)/4$.
Thus the exact final distance from the polar factor is at most
$(1-1/128)^{2^{14}}\le e^{-128}$. On the norm-two ball the cubic
map is Lipschitz with constant $8$ by telescoping. Each integer step
rounds just the output, at cost $\le48/L$ in operator norm.
The script checks the propagated error stays below $2^{-65}$,
justifying the ball and giving error below $2^{-65}$ for the
half overlap including the exact iteration residual.

For this approximate overlap the counts of complex singular values
below $255/65536,257/65536,1/3$ are exactly $0,4,4$. The test
takes the inertia of the shifted Gram matrix by fraction-free
elimination with all leading minors nonzero. The pivot signs are
those of successive leading-minor ratios. Perturbation therefore
places the four actual small heights strictly in
$(0.99/256,1.01/256)$ and the remaining block heights above $1/4$.
All other orbits apart from its conjugate have flat heights above
$0.49$ by (F1). Their changes are bounded by
$8\sqrt2/1024$ from the link chord and the sign comparison in
[D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md#L83-L89).
This certifies eight complex soft slots on an actual finite example.
It does not replace the large-side argument.
