# A discrete scalar bound and the two-chirality threshold

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

## 1. The Green form

For finitely supported lattice scalars on $\mathbb Z^4$ write
$\mathcal E(g)=\sum_{x,i}|g(x+i)-g(x)|^2$, and use counting norms.
For nonnegative finitely supported $V$ we claim
$$
    \sum V|g|^2\le
    \left(\frac{\sqrt6}{8\pi}\|V\|_2+\tfrac14\|V\|_\infty\right)
                  \mathcal E(g).                                   \tag{1}
$$
Here the continuum constant is the sharp dimension-four Sobolev
constant (G. Talenti, *Best constant in Sobolev inequality*,
Ann. Mat. Pura Appl. **110**, 1976, 353–372). In the convention
$\|u\|_4^2\le S^{-1}\|\nabla u\|_2^2$, substitution of
$(1+|x|^2)^{-1}$ gives $S=8\pi/\sqrt6$.

Let $f$ be finitely supported and extend it to $f_0$ constant on
the centered unit cubes. Denote the symbol of the lattice Laplacian
by $l(p)=4\sum_i\sin^2(p_i/2)$ and write
$m(p)=\prod_i\operatorname{sinc}(p_i/2)$, with
$\operatorname{sinc}(s)=\sin(s)/s$ continued at zero.
We first compare, on the momentum cube $[-\pi,\pi]^4$ off zero,
$$
          \frac1{l(p)}-\frac{|m(p)|^2}{|p|^2}\le\tfrac14 .           \tag{2}
$$
Indeed for $0<x\le\pi/2$,
$$
     0\le\frac1{4\sin^2 x}-\frac1{4x^2}
          \le\frac14-\frac1{\pi^2}<\frac16 .
$$
The difference increases since $\sin^3 x\ge x^3\cos x$.
For the last inequality, the logarithmic derivative of
$\sin^3 x/(x^3\cos x)$ has the sign of
$x(3-2\sin^2 x)-3\sin x\cos x$. This expression starts at zero
and has derivative $4\sin x(\sin x-x\cos x)\ge0$.
Thus $p_i^2-l_i\le l_i p_i^2/6$ for $l_i=4\sin^2(p_i/2)$.
Sum, then use $\sum l_i p_i^2\le l(p)|p|^2$. Finally
$1-|m|^2\le\sum_i(1-\operatorname{sinc}^2(p_i/2))\le |p|^2/12$
by $\sin x\ge x-x^3/6$ on the same interval. This proves (2).

The Fourier transform of $f_0$ on the momentum cube is
$m(p)\widehat f(p)$. Dropping the other cubes in its nonnegative
continuum Green form and using (2) gives
$$
 \int_{[-\pi,\pi]^4}\frac{|\widehat f|^2}{l(p)}\,\frac{dp}{(2\pi)^4}
 \le \int_{\mathbb R^4}\frac{|\widehat f_0|^2}{|p|^2}\,
                                      \frac{dp}{(2\pi)^4}
                      +\tfrac14\|f\|_2^2
 \le S^{-1}\|f\|_{4/3}^2+\tfrac14\|f\|_2^2 .                        \tag{3}
$$
The second inequality is dual continuum Sobolev, by taking the
supremum of the squared pairing over unit homogeneous gradient norm.
Use (3) in Fourier Cauchy for $|\langle f,g\rangle|^2$ with the
other factor $\mathcal E(g)$. Take $f=\sqrt V\,u$, $\|u\|_2=1$.
Hölder gives $\|f\|_{4/3}^2\le\|V\|_2$ and
$\|f\|_2^2\le\|V\|_\infty$. Supremizing proves (1).
In particular $\|g\|_4^2\le(S^{-1}+1/4)\mathcal E(g)$ by taking
$V=|g|^2/\|g\|_4^2$ if $g\ne0$.

## 2. A uniform form gap on at least one sign

Use the conventions of [Faces](faces.md). Suppose the total
fundamental Wilson deficit on the torus satisfies
$$
                        E=\sum E_p\le 27/4 .
$$
There is a chirality $\tau$, chosen once for the field, such that
**every** spinor $w$ of this chirality supported in a box with
its one-step neighborhood lifting injectively satisfies
$$
             e^2\le 8000\|Dw\|_2^2 .                                \tag{4}
$$
The box can depend on $w$. No estimate on the other sign is needed.

Indeed Jensen at each four-face average gives
$\sum_x|G(x)|^2\le\sum_p d_p^2\le 8E$. The sum over the two
Hodge projections has this same norm squared. Choose the sign
with $\|\pi_\tau G\|_2\le2\sqrt E$.
The nonnegative scalar $B$ satisfies
$\|B\|_1\le 8E,\ \|B\|_\infty\le6\epsilon^2$,
$\|B\|_2\le\epsilon\sqrt{48E}$. Also
$|\pi_\tau G|\le\sqrt6\epsilon$. Hence for
$$
   V=(\sqrt{8/3}\,|\pi_\tau G|+3.65 B)/.961
$$
we have, at $E\le27/4$,
$$
    \|V\|_2\le(6\sqrt2+3.65\cdot.3)/.961<10,\qquad
    \|V\|_\infty\le(4\epsilon+3.65\cdot6\epsilon^2)/.961<.08 .
$$
Apply (1) to $g=|w|$ extended by zero on the lift, using $V$ only
on the support. Edge unitarity gives $\mathcal E(g)\le e^2$.
Since $10\sqrt6/(8\pi)+.08/4<.996$, Faces (1) implies
$.961\cdot .004e^2\le28\|Dw\|_2^2$, proving (4).

Thus two nonzero spinors of opposite chiralities with such
supports and $\|Dw\|_2=o(\|w\|_4)$ cannot coexist at this energy.
Indeed (1) in its rough form gives $\|w\|_4^2\le (S^{-1}+1/4)e^2$.
The deduction uses the full torus energy. The next
[construction](extension.md) replaces the torus outside a local
region and supplies the second sign on the new field.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
