# Regular Ward poles through the heavy mass

For $N=3t\ge36$ and $-1/2\le m<0$, the homogeneous field of the [two-zero construction](negative_mass_zero_pair.md) isolates precisely its two charged momenta. Its two-layer split therefore supplies two independently regular Pfaffian zeros for the full-origin Ward numerator, including at the measured mass $m=-1/2$.

Put $d=-m$, $a=1-d=\cos\theta$, with $0<\theta\le\pi/3$. Take the source's spatial rotations $R_x(\theta),R_y(\theta),I$ and its temporal rotation $R_z(\phi)$, with $\phi$ the least $(6j+3)\pi/N\ge2\pi/3$ for integer $j$. Then $2\pi/3\le\phi<5\pi/6$. At periodic spatial momenta $p_1,p_2,p_3$ and antiperiodic temporal momentum $p_0$, write $x=1-\cos p_1$, $y=1-\cos p_2$, $z=\cos p_0$, $c=\cos\phi$, $h=1-zc$. In the three Cartesian colors the Hermitian part of $D_W(m)$ with $p_3=0$ has diagonal entries
$$
A+h,\qquad B+h,\qquad C,\qquad
A=x+ay,\quad B=y+ax,\quad C=d+a(x+y)+1-z.
$$
Each off-diagonal entry is purely imaginary. In the color planes $xy,yz,zx$ their squared moduli are $(1-z^2)(1-c^2)$, $d(2-d)x(2-x)$, $d(2-d)y(2-y)$, respectively. These follow by taking the Hermitian part of each Fourier shift $e^{ip_j}R_j$. The real part of the triple off-diagonal product vanishes, and $h^2-(1-z^2)(1-c^2)=(z-c)^2$. The determinant is
$$
\begin{aligned}
D&=C(z-c)^2+R,\\
R&=[AB+h(A+B)]C\\
 &\quad-d(2-d)[(A+h)x(2-x)+(B+h)y(2-y)].
\end{aligned}
$$

**Exact positivity.** The common box has $0\le x,y\le2$, $-7/8\le c\le-1/2$, $0\le d\le1/2$. On each indicated $z$ interval the [rational verifier](check_heavy_ward_zero_isolation.py) computes the tensor Bernstein coefficients in variable order $(x,y,z,c,d)$. A degree $n$ uses $\binom nj u^j(1-u)^{n-j}$ for index $j=0,\ldots,n$ after mapping the corresponding interval to $0\le u\le1$. All coefficients are nonnegative.

| Polynomial | $z$ interval | Degrees | Coefficients | Zeros | Minimum for $j_x+j_y>0$ |
|---|---|---|---:|---:|---:|
| $R$ | $[-1,0]$ | $(3,3,2,1,3)$ | 384 | 24 | $3/16$ |
| $D$ | $[0,1]$ | $(3,3,3,2,3)$ | 768 | 3 | $23/24$ |

These degrees follow by expansion of the displayed polynomials. The verifier evaluates each on the rational grid $u=j/n$ and inverts the Bernstein evaluation matrix one coordinate at a time. To see strictness on the closed box, the basis weights with $j_x+j_y>0$ sum to
$$
1-(1-x/2)^3(1-y/2)^3.
$$
Thus for $x+y>0$ the determinant is strictly positive on both $z$ intervals, including $x=2$ or $y=2$ and every face of the other three variables. The first two leading principal minors are positive there since $h>0$ and
$$
(A+h)(B+h)-(1-z^2)(1-c^2)=AB+h(A+B)+(z-c)^2>0.
$$
For $x=y=0$ the eigenvalues are $1-\cos(p_0+\phi)$, $1-\cos(p_0-\phi)$ and $d+1-z>0$. Adding $(1-\cos p_3)I$ leaves precisely $p_1=p_2=p_3=0$, $p_0=\pm\phi$ as possible zeros.

At each selected momentum the null color is $e_x\pm i e_y$ in the source convention. On this color the spatial Dirac part is $\sin\theta\, e_z(\pm i\gamma_1-\gamma_2)$ and its spin kernel has dimension two. The source's two-layer perturbation and retuning now apply unchanged. Their period determinant has a simple factor in each charge, so the oriented Pfaffian has a nonzero gauge derivative. In the magnetic mark the temporal cosines at $t,t+1$ are $-1,-\cos\phi$. The electric mark uses $\sin\phi(1-\cos\phi)\ne0$. These verify the nonzero factors in the source's sixteen-link character at every mass in the stated interval. The reflected two-history coefficient and its tail follow from the [full-origin projection](reflected_ward_poles.md).

Replay with `python3 -I -B check_heavy_ward_zero_isolation.py`.

OpenAI Codex scope researcher `scope_review` derived the homogeneous determinant and rational certificate. The coordinating OpenAI Codex author checked the principal minors, all boundary faces, split hypotheses, and replayed both the isolation and crossing verifiers. Human operator Li Botao, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107).
