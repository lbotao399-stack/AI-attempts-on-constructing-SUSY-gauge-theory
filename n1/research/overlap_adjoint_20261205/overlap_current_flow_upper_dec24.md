# Projection above the shrinking interval and local quadratic limits

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap D01.2 and E13.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep all the [projection data](overlap_current_flow_projection_dec24.md)
at **3958deca6d71c6f0cd8253d06663e87af7a4e4f7**.
Earlier inputs here refer to main
**ecbd69174f58de0c81351b4601b8668d4b899e75**.
The estimate there has a power of $\ell=1+\log\beta$
even for fixed $t$. For the large heights we will use
the following bound, with no such loss. Put
$t_0=(\ell/\beta)^{1/4}$. For each fixed $1\le r<\infty$,
$$
 \boxed{\displaystyle
 \left\|\ \|\Pi_t v\|_2\ \right\|_{L^r(\mathbb P_m)}
       \le C_r t(1+|\log t|)\|f\|_{C^1}
                                 \qquad (t_0\le t\le1).}           \tag{1}
$$
We also prove the [quadratic clover limit (3)](overlap_edge_clovers_dec23.md)
with arbitrary original period $N\ge2n$, where $n$ is the
physical tile side in [counts §2](overlap_current_flow_tiles_dec24.md).
Both statements hold for every $0\le m\le1$.

## 1. Uniform sums inside a physical box

Choose nested physical boxes inside a lift of that tile,
with fixed margins and the test support in the smallest
one. At a fine site $x$ write $U_h(x)$ for the fundamental
square in one plane with side $h$ and
$X_h(x)=\beta|1-U_h(x)|^2/h^2$. Set $\sigma=\beta^{-1-1/440}$.
For $h$ dyadic through $2/t_0$, every plane and $z\ge0$,
we have on the outer physical box $\mathcal B$
$$
           a^4\sum_{x\in\mathcal B\ {\rm sites}}
                  X_h(x)\mathbf1_{\{X_h(x)\ge z\}}
                   \le C(e^{-c z}+h^2\sigma) .                     \tag{2}
$$
Here and below the statements on fields in this section
hold simultaneously except for probability $C_M\beta^{-M}$
for every fixed $M$. Indeed on the torus $2n$ use
[rectangle moments (1)](overlap_rectangle_moments_dec13.md)
at the comparison mass of counts §2. Discard the terms
outside $\mathcal B$ by positivity and use $2an$ fixed.
This gives (2) at the cost $e^{-(2n)^4\sigma}$. All
the squares used in (2) lie inside the tile. Apply
counts (3)–(4) once to failure of these inequalities.
Since $X_h\le4\beta/h^2$, integration in $z$ yields
$$
        a^4\sum_{x\in\mathcal B\ {\rm sites}}(X_h+X_h^2)
                                 \le C(1+\beta\sigma)\le C'.       \tag{3}
$$
At $h=1$ one may use also
$a^4\sum X_1\mathbf1_{\{X_1\ge C_1\ell\}}\le C\sigma$
by choosing $C_1$ large. These statements apply to fixed
translates within the margins.

## 2. The cutoff of a spectral column

Use [curvature projection §§3–4](overlap_current_products_low_dec23.md)
with a second cutoff to remove the exterior of the lift.
Here are details of the change. For a spin-color column $z$,
the [November local estimate (3)](plaquette_low_mode_count.md)
in the original covariant differences gives
$$
        \|\nabla z\|_2^2\le28\|Dz\|_2^2+2(z,Wz),
$$
where $W$ is thirty times the indicated local maximum of
adjoint face chords. On an intermediate box (2) gives
$$
 W\le C t_0^2+W_{\rm bad},\qquad
          a^4\sum_{x\ {\rm in\ the\ box}}W_{\rm bad}(x)^2
                                     \le C\sigma/\beta .
$$
Take just faces with $X_1\ge C_1\ell$ in the second term.
Use boxes of side $R=\lceil1/t_0\rceil$ on a lift, marking
those with $\sum W_{\rm bad}^2$ larger than a sufficiently
small fixed constant. Use whole boxes only in the region
of this estimate. Multiply the distance cutoff of that
proof, rising from zero on the marked boxes to one at
distance $R$, by a smooth physical cutoff equal to one
on a neighborhood of the test support and zero with fixed
margin inside the intermediate box. Denote the product by
$\chi$. No partially tested box intersects its support.
The extra differences cost $Ca\le C/R$.

The $R$-neighborhood of the marked boxes has at most
$C a^{-4} R^4\sigma/\beta$ sites. With unit test norm use
$C_1\ell$ on the truncated part of the clover square and
the tail of (2) on the rest to get
$$
                 \|(1-\chi)v\|_2^2
                    \le C(\ell R^4\sigma/\beta+\sigma)\le C'\sigma .
$$
For $\psi=\Pi_t v$, set $z=\chi\psi$. By exponential
locality of $D$, $\|[D,\chi]\|\le C/R$. Thus
$\|Dz\|_2\le(t+C/R)\|\psi\|_2$. On the unmarked boxes
use the four-dimensional Sobolev estimate of curvature
projection §3 on $|z|$. This bounds the contribution
of $2W_{\rm bad}$ by at most
$\tfrac12(\|\nabla z\|_2^2+R^{-2}\|z\|_2^2)$ on choosing
the marking constant small. The marked contribution
is zero. It follows that $\|\nabla z\|_2\le C t\|\psi\|_2$.

For clarity, in curvature projection (7)–(8) the transported
linear squares divided by $g h^2$ have scaled counting
two-norm at most $C/h$ by (3), with $a^4$ in the squared
norm. The noncommuting remainder costs at most
$C\beta^{-1/2}$ there by the $X_h^2$ estimate. The
four original leaf transports and the successive square
translations cost at most $Ch\|\nabla z\|_2$ in the
translated test column, plus $Cah\|z\|_2$ for the
change of the profile. Use the same ordered product of
four squares as in that proof. Telescoping to the largest
dyadic side through $1/t$ therefore gives
$$
  \|\Pi_t v\|_2^2\le
   C\big(\sqrt\sigma+t+(t+a+\beta^{-1/2})(1+|\log t|)\big)
                                                 \|\Pi_t v\|_2 .
$$
All translates involved stay inside $\mathcal B$ with
the spin signs removed on the lift. This proves (1)
by the deterministic bound $C\sqrt\beta$ on failure.

## 3. A fixed fine displacement

For any fixed displacement $e$, fixed return path with
adjoint transport $T_e(x)$ and positive planes $p,q$,
put $J_{pq,e}=F_p(x)\cdot T_e(x)F_q(x+e)/(3g^2)$.
For deterministic $|w_x|\le1$ supported inside the
chosen physical box, with $K$ of [clovers (1)](overlap_edge_clovers_dec23.md),
$$
  \boxed{\displaystyle
        \left\|a^4\sum_{x\ {\rm sites}} w_x
             [J_{pq,e}(x)-K(p,q;e)]\right\|_{L^r(\mathbb P_m)}
                             \longrightarrow0 .}                  \tag{4}
$$
Indeed at $2n$ the exponential comparison in clovers §§2–3
has $d=2an$ fixed. For any fixed sufficiently small
$\epsilon>0$ the probability of a deviation larger than
$\epsilon$ is at most $e^{-c_\epsilon (2n)^4}$ eventually,
uniformly over the stated weights and comparison mass.
The same proof works at this coupling since it uses
$\beta/\log(2n)$ in a compact positive interval, the
open-box inequalities and the pressure second moment
there. Apply counts (4) on that tile. The deterministic
bound on the sum is $C\beta$. This gives (4) by first
holding $\epsilon$ fixed and then sending it to zero.
Uniformity means a supremum of the individual norms.
The absolute sums are bounded in all fixed moments by (3).

One consequence used below is that on a fixed finite
collection of paths within a bounded fine neighborhood
of each $x$, one can replace all the transports between
the same endpoints by one prescribed return path in a
bilinear clover sum. After a tree choice inside that
neighborhood, each relative transport differs from one
by at most a fixed sum of fundamental face chords there,
by a finite filling and telescoping. Each clover divided
by $g$ is bounded by $C$ times a fixed sum of $\sqrt{X_1}$.
Thus (3) and Hölder on the physical box bound the absolute
error by $C\beta^{-1/2}$ on the good event. The failure
cost is negligible in every fixed moment. This avoids
any estimate on a negative moment of the fermion mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
