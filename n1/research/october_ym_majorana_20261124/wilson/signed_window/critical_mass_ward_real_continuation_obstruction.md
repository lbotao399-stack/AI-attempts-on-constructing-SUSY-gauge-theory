# Why the static orientation and the regular weak Ward zero do not continue the real crossing

At $t=N/3$ the [exact physical polynomials](critical_mass_true_ward_leading_polynomials.md) for the Ward numerator $B$ and fitting determinant $D$ have degrees $d=12N^4-2t$ and $d-1$, with leading coefficients $a_B,a_D>0$. Write $r=a_B/a_D$ for their known static slope. A simple real weak-coupling root of fitted-mass slope one, these two exact leading data, and strict transfer transversality leave open whether a real numerator root persists to logarithmic coupling. The following constructions give a regular disappearance within a prescribed negative-mass interval.

For the **actual undivided polynomials** the global oriented degrees on the real bare-mass line are zero for $B$ and one for $D$. Indeed for a regular real value the sum of derivative signs at its preimages is half the difference of the two signs of the polynomial minus that value at $+\infty$ and $-\infty$. The positive even-degree numerator has equal signs there; the positive-leading odd-degree determinant has opposite signs. Continuity gives at least one real zero of the undivided fitting determinant, with no location or nonvanishing thermal-partition conclusion at that zero. The degree of the *ratio* instead weights each regular numerator crossing by the additional sign of its denominator and cannot be computed from the two leading coefficients alone.

**Degrees and real orientations.** Let $m_w$ be the weak bare root, $x=m-m_w$, and fix $a>0$. Use the dimensionless continuation parameter $\lambda=g^2\log N/K$, so weak coupling at a fixed cutoff approaches zero and the physical running is $\lambda=1$. Put $k=(d-4)/2$ and consider the following real polynomials as comparison data:

$$
 \begin{aligned}
 B_\lambda^{\rm ex}(x)&=a_B (x^2+a x+\lambda a^2/2)(x^2+a^2)(1+x^2)^k,\\
 D_\lambda^{\rm ex}(x)&=a_D (x^3+2a x^2+r a^3)(1+x^2+x/k)^k .
 \end{aligned}                                                        \tag{1}
$$

They have precisely the two prescribed degrees in $m+4$, the same positive leading coefficients and the same limiting ratio divided by $m+4$. The factors raising their degrees are distinct and positive on the real line. The construction also permits the two leading coefficients to be any positive real-analytic functions of the continued parameter where the data are measured, by using their positive ratio in (1). Throughout $-a\le x\le a$ the cubic in $D_\lambda^{\rm ex}$ is $x^2(x+2a)+ra^3>0$. At $\lambda=0$ the ratio $B_0^{\rm ex}/D_0^{\rm ex}$ has derivative one at $x=0$. Indeed $(B_0^{\rm ex})'(0)=a_Ba^3=D_0^{\rm ex}(0)$. Its other real root is $x=-a$. For $0\le\lambda<1/2$ the two roots are

$$
             x_\pm(\lambda)=\frac a2[-1\pm\sqrt{1-2\lambda}] .       \tag{2}
$$

Both are regular fits. The derivative at either root has the sign of $2x_\pm+a$, so their local real degrees are opposite. At $\lambda=1/2$ they meet at $x=-a/2$, still with a strictly positive fitting determinant. The second $x$ derivative of the numerator and its first $\lambda$ derivative there are respectively twice and $a^2/2$ times the same strictly positive nonquadratic factor. Thus this is a nondegenerate double root. At every $\lambda>1/2$ the quadratic is $(x+a/2)^2+(2\lambda-1)a^2/4>0$, and the numerator has no real zero anywhere. One can take $a$ of order $1/\beta_N$ and prescribe the collision inside a chosen negative window by $m_w-a/2$. If $m_w$ has its weak $N^{-4}$ scale, the opposite root is then outside a weak bare window of width $O(1/N)$ at $\lambda=0$. A fit which follows only the weak simple root cannot see the initial opposite index there.

**A genuine positive spectral realization of this sign history.** The compatibility with thermal positivity can be checked at the level of the full two measured spin projections and their exact row identity. On a two-state graded Hilbert space take positive transfer eigenvalues $1,e^{-E}$ with $E>0$, assigning opposite fermion parity to the two states. In a positive temporal spin component let the odd mass-spinor row have both off-diagonal entries one; in its reflected component take the adjoint. The positive midpoint weight in each orientation is $w=e^{-NE/2}/(1+e^{-NE})$. For $u=N/2-t$ the reflected parity pair is $P_+(t)=P_-(t)=2 w\cosh(uE)$. Thus its two RC traces are

$$
 c_1=0,\quad c_2=4w\cosh(uE),\quad
 \partial^c c_1=0,\quad \partial^c c_2=-4w\sinh(uE)\sinh E .         \tag{3}
$$

The temporal frequency weights and the interchange of the two reflected projections are exactly those used to prove the [signed Ward transversality](critical_mass_true_ward_transversality.md). Assign real coefficients $h_+,h_-$ to the electric part of the same two oriented entries and take its adjoint for the reflected component. Define the magnetic part by subtraction from the full row. Consequently its mixed squared-weight replacements in the positive projection are $w h_+e^{uE}+w h_-e^{-uE}$, and the reflected projection interchanges $u$ and $-u$. With the original mixing blade identity $T_0=\gamma_0\chi^E$, central differentiation gives

$$
 \begin{aligned}
 \tau_1&=-2w(h_++h_-)\sinh(uE)\sinh E,\\
 \tau_2&=-2w(h_+-h_-)\cosh(uE)\sinh E .
 \end{aligned}                                                        \tag{4}
$$

Use $s+2\tau=(\partial^c c_2,\partial^c c_1)$ for the supercurrent traces. At every $0<t<N/2$ the measured transversality $-c_2\partial^c c_2$ is strictly positive. For $h_++h_-=1$ the determinant is $-c_2\tau_1>0$ and the mixing row never vanishes, yet the exact fit is

$$
     \frac{s_2\tau_1-s_1\tau_2}{c_1\tau_2-c_2\tau_1}
                    =-(h_+-h_-)\sinh E .                             \tag{5}
$$

On the real window take $h_\pm=\tfrac12[1\mp(B_\lambda^{\rm ex}/D_\lambda^{\rm ex})/\sinh E]$. The resulting actual positive-transfer fit is exactly the analytic ratio (1) with its two roots, collision, and subsequent strict positivity. If $r$ lies in a fixed compact subset of $(0,\infty)$, the absolute ratio on $|x|\le a$, $0\le\lambda\le1$ is at most $Ca$ for $0<a\le1$. Indeed the cubic lower is $r a^3$ and the quartic numerator is $O(a^4)$ there; the ratio of the degree-raising factors is bounded by a fixed constant since $|x|/(1+x^2)\le1/2$. Hence one may choose $E=\sqrt a$ as $a\downarrow0$, placing both $h_\pm$ and both magnetic coefficients $1-h_\pm$ strictly between zero and one for large cutoffs. At $a$ a positive fixed multiple of $1/\beta_N$, (3) then also realizes the subexponential, faster-than-power attenuation of the mass projections at interior fractions.

The explicit thermal operator realizes the fitted ratio and the Ward spin relations. Polynomial (1) separately matches the measured numerator and determinant degrees and their leading data. Neither construction identifies the microscopic Wilson integral. The continuation that fails here has a regular fitting denominator throughout the collision: exclusion of poles and mixing zeros on the followed branch would still allow it. A Wilson-specific sign bracket, a noncanceling degree on a controlled mass boundary, or an independent sign constraint on the derivative at every real zero would exclude this mechanism.

**Fixed bare rows and a monotone mass-dependent transfer.** The same loss of the real root is possible with electric, magnetic, and full rows independent of both bare mass and continued coupling. Use two independent copies of the preceding graded pair, with transfer eigenvalues $(v_1,v_1e^{-E})$ and $(v_2,v_2e^{-E})$. In each copy keep the same full odd row with both off-diagonal entries one. Fix the two oriented electric entries to $(3/4,1/4)$ in the first copy and $(1/4,3/4)$ in the second. All complementary magnetic entries and the supercurrent defined by its exact row identity are then fixed. The two midpoint weights differ only by their factors $v_i^N$ before common normalization. The mass correlations in (3) are unchanged. Equations (4)–(5) now give strictly positive fitting determinant before the midpoint and the exact mass

$$
          \mathfrak m=\frac{\sinh E}{2}\frac{v_2^N-v_1^N}{v_2^N+v_1^N}.          \tag{6}
$$

Take $a$ a positive fixed multiple of $1/\beta_N$, $E=\sqrt a$, and define

$$
 \epsilon=\frac{8}{N a\sinh E},\qquad
 v_1=(x+1)(x+2),\qquad
 v_2=v_1+\epsilon(x^2+a x+\lambda a^2/2).                             \tag{7}
$$

On $|x|\le a$, $0\le\lambda\le1$ and sufficiently large $N$, both $v_i>0$ and both derivatives with respect to $m$ are strictly positive. In fact $\epsilon\to0$ and the quadratic $v_2$ has two simple real roots converging uniformly to $-1,-2$. Like $v_1$ it is a positive constant times a product of two positive affine mass factors with bounded shifts throughout this window. Thus the transfer is positive, injective and strictly increasing as a Hermitian form, in one common mass-independent basis. The sign of (6) is precisely that of the quadratic in the last term of (7). At $(x,\lambda)=(0,0)$ its bare-mass derivative is

$$
                 \frac{N\sinh E}{4v_1(0)}[v_2'(0)-v_1'(0)]
                        =\frac{N a\epsilon\sinh E}{8}=1 .
$$

Both roots, their orientations, their regular merger, and the absence of real roots on the window at $\lambda=1$ follow exactly as in (2). This finite-dimensional transfer example isolates the limitation of using positive mass susceptibility of the empty transfer, even together with fixed original source matrices, to infer a sign for the ratio of the two projected responses. Its spectrum and its rows are explicit comparison data; they do not compute the Wilson transfer.
