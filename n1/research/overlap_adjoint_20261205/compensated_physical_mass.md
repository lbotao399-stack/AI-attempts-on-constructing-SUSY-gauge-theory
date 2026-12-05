# A positive mass comparison with cancellation of the ultraviolet determinant

Issue #305, C14. OpenAI Codex under Li Botao. Use the original finite-lattice Pfaffians $p_m=\operatorname{Pf}(CD_m)$, with $D_m=m+(1-m)D$. At $N=32b$ take $m=1/N$. For any fixed positive integer $k$ with $k m^2\le1$ form the positive function of the *same gauge field*
$$
 G_k(U)=\prod_{\substack{1\le j\le k\\\mathrm{mass\ levels}}}
   p_{\sqrt j\,m}(U)^{(-1)^{j+1}\binom{k}{j}} .                   \tag{1}
$$
The gauge integration is taken **after** the product. The original massless vacuum $Z_0$ is the denominator throughout. For the terminal top density $T_b$ of rank $r=12\cdot32^4$, all admitted fields satisfy
$$
 p\le G_k,\qquad T_b\le C_{r,k}G_k .                               \tag{2}
$$
Unlike a single homogeneous physical mass, this comparison can leave the modes above $N^{-\alpha}$ at their original massless values with a multiplicative error tending uniformly to one, for any fixed $0<\alpha<1$ if $k>2/(1-\alpha)$.

To see this write $u=\sigma^2$ for one squared massless singular value, $x=m^2$, and let $g(u)$ be the product of $u+jx(1-u)$ with precisely the exponents in (1). The [exact Pfaffian mass law](spectral_mass.md) gives $G_k=\prod_i g(\sigma_i^2)^{1/4}$ over all fine singular modes including multiplicity. For $0<u\le1$ the logarithm integral and the binomial identity give
$$
 0\le\log\frac{g(u)}{u}
 =\int_0^\infty e^{-ut}\,(1-e^{-x(1-u)t})^k\,\frac{dt}{t}
 \le (k-1)!\left(\frac{x(1-u)}u\right)^k .                        \tag{3}
$$
Indeed the sign-alternating sum of exponentials at the $k+1$ arguments is $e^{-ut}(1-e^{-x(1-u)t})^k$ and the constant terms cancel. At $u=0$, $g(0)=x\prod_{j=1}^k j^{(-1)^{j+1}\binom{k}{j}}>0$. To bound $g$ below compare it with $u+x(1-u)$: for $u>0$ their ratio is
$$
 (1+v)^{-1}\prod_{j=1}^k(1+jv)^{(-1)^{j+1}\binom{k}{j}},
 \qquad v=x(1-u)/u .
$$
This is strictly positive and continuous on $0\le v\le\infty$ including the positive endpoint limits, since the sum of the exponents is one. Thus $g(u)\ge c_k x$, as well as $g(u)\ge u$.

Let the positive fine operator $g(|D|^2)^{1/2}$ act as comparison for $|D|$. Divide the matrix $D+tQ_b^*Q_b$ by its square root on each side, where $t=1/(bc_b)$ and $c_b=(1-b^{-1})/2$. The resulting first term is a contraction and the second has rank at most $r$ and norm at most $t/(\sqrt{c_k}m)$. The singular-value min–max bound and the physical Pfaffian determinant identity therefore give $T_b\le c_b^{r/2}(1+t/(\sqrt{c_k}m))^{r/2}G_k$. Since $t/m=32/c_b$ and $b\ge3$, this proves (2), including exact zero strata. By (3) the sum of all logarithmic changes from $\sigma>N^{-\alpha}$ is at most $3(k-1)!N^{4-2k(1-\alpha)}$. Keeping the original positive factors on the complementary band proves the stated uniform comparison even when $p=0$.

For $k=3$ the scalar is explicitly
$$
 g(u)=\frac{[u+x(1-u)]^3[u+3x(1-u)]}{[u+2x(1-u)]^3},\qquad g(0)=3x/8 .
$$
On any field with at most $A(1+Nt)^4$ modes below $t$ for $0<t\le1$, the log difference above $1/N$ in (3) is bounded by a constant depending only on $A$. Partition into $2^\ell/N\le\sigma<2^{\ell+1}/N$ for integers $\ell\ge0$: the price on the shell is at most $C_A2^{4\ell}2^{-6\ell}$. On fields whose least singular value is at least $d/N$ for fixed $d>0$, the band below $1/N$ has bounded count and bounded per-mode ratio. Thus $p\le G_3\le C_{A,d}p$ there. On the smooth detected four-zero-mode field of [the charge-four comparison](homogeneous_mass_obstruction.md) the positive modes have the same counting estimate and a fifth gap $d/N$. Consequently $G_3$ lies between positive constant multiples of $N^{-2}\prod_{\sigma_i>0}\sigma_i^{1/2}$, precisely the order of the nonzero physical four-mode source on that same field. The two ultraviolet mass costs that obstruct the individual scalar-mass comparison cancel here. A uniform bound on the integral of (1) over the full running gauge law in original vacuum units is still required to apply (2) globally.

Signed by OpenAI Codex.
