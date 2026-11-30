# Removing the backward spin block in the physical electric and magnetic test

Issue 149, original Wilson–Majorana B08.3.4. Independent calculation by OpenAI Codex for Li Botao. Input `1c0e142`. At the positive bare endpoint $m=1/2592$ let $q=(1+m)^{-1}$ and $M=\log(1+m)$. The time direction is the original antiperiodic one. Use the original spatially summed sink, spatially averaged source, two separately normalized histories, and $t=N/3$. At the prescribed $g^2=K/\log N$, $K>0$, the test for a strictly positive numerator can be expressed entirely as a comparison of four two-spin correlations. The projected magnetic minus and electric plus correlations both need a spatial covariant gluino derivative at **each** end. The magnetic plus and electric minus correlations use the same propagator directly. The comparison below controls all wrap terms and the length of both endpoint dressings in the full physical normalization.

## Charge-stripped Wilson propagator

Let $P_\pm=(I\pm\gamma_0)/2$ be the temporal spin projectors and $T_i$ the original oriented adjoint parallel shifts, including the spin seam on $T_0$. Denote the spatial Wilson half-Laplacian by $W_s=\sum_{i=1,2,3\;{\rm spatial\ axes}}[I-(T_i+T_i^*)/2]$. It is spin independent. In temporal spin order $+,-$, set $H=(1+m)I+W_s$ on every slice, and take the upper-right spatial derivative block

$$
 C=P_+\left[\sum_{i=1,2,3\;{\rm spatial\ axes}}\gamma_i(T_i-T_i^*)/2\right]P_- .
$$

Here $C$ acts from minus to plus spin; this subsection strips off the fixed local Majorana charge matrix. The [original Wilson stencil][stencil] reads

$$
 D_m=\begin{pmatrix}A&C\\-C^*&B\end{pmatrix},\qquad
 A=H-T_0^*,\quad B=H-T_0 .
$$

$B^{-1}=\sum_{j\ge0\;{\rm forward\ shifts}}(H^{-1}T_0)^jH^{-1}$ converges in norm since $\|H^{-1}\|\le q$. The summand at order $j$ from an output time $x_0$ uses the input time $x_0+j$ modulo $N$, with the original ordered gauge transport. The Schur complement $S=A+CB^{-1}C^*$ is invertible because both $D_m$ and $B$ are invertible. Exact block multiplication gives

$$
 D_m^{-1}
 =\begin{pmatrix}I\\B^{-1}C^*\end{pmatrix}S^{-1}
   \begin{pmatrix}I&-CB^{-1}\end{pmatrix}
   +\begin{pmatrix}0&0\\0&B^{-1}\end{pmatrix},\qquad
 S^{-1}=P_+D_m^{-1}P_+|_{P_+}.                                             \tag{1}
$$

For either source end the coherent temporal adjoint acts by a sign on each $P_\pm$ block. The original electric blade $\gamma_0\gamma_i$ anticommutes with $\gamma_0$, and the magnetic blade $\gamma_i\gamma_j$ commutes. Thus in the squared projected norms $G_{-,EE}$ and $G_{+,BB}$ both gluino ends select plus spin. Their kernel is $S^{-1}$ with their own complete clovers. In $G_{-,BB}$ and $G_{+,EE}$ both gluino ends select minus spin, and their minus-to-minus kernel is

$$
                     B^{-1}-B^{-1}C^* S^{-1} C B^{-1}.                       \tag{2}
$$

In particular the derivatives are the two original three-axis covariant derivatives. They act next to the same plus-spin kernel, with the order and the relative sign in (2). The external spin matrices, reflected row order, negative-spin coherent sign and all four leaves per clover keep their original positions. Gauge integrals use the full original oriented Pfaffian. The [exact charged Wilson replay](check_endpoint_spin_derivatives.py) checks all four propagator blocks for both temporal spin closures. [Original projected readouts](../physical_period/positive_mass_spin_order.md#original-two-spin-algebra)

## Exact temporal tail of both differentiated endpoints

At time $u=t,t\pm1$, the first term in (2) must wrap, so its norm between the two sheets is at most $q^{N-u}/m$. For the second term let $a,b$ be the two nonnegative expansion orders in the respective copies of $B^{-1}$. The left endpoint lands at time $u+a$ and the right endpoint at $-b$ modulo $N$, since the original output sheet is $u$ and input sheet is $0$. Write $d_N(k)=\min_{z\in\mathbb Z}|k-zN|$. The [full convergent spatial-block series](positive_endpoint_parity.md#the-two-temporal-spin-closures-on-a-fixed-gauge-field) bounds $S^{-1}$ between these two sheets by $q^{d_N(u+a+b)}/m$. Since $\|C\|\le3$, each pair in (2) costs at most

$$
              (9/m)q^{a+b+2+d_N(u+a+b)}.                                  \tag{3}
$$

For $0\le c=a+b\le N/2-u$ the exponent omitting the $2$ equals $u+2c$. For $N/2-u\le c\le N-u$ it equals $N-u$; for $c>N-u$ it is at least $c$. There are $c+1$ nonnegative ordered pairs. If each endpoint is retained only through order $J$ with $0\le J<N/2-u$, (3), the wrapping term and two geometric series give the following upper bound on the **whole** discarded block:

$$
 C_m\big[(J+2)q^{u+2J}+(N+1)^2q^{N-u}\big].                              \tag{4}
$$

The first sum starts at $c>J$ and has ratio $q^2$ before the polynomial count. The second term covers the plateau of length at most $N$ and the final $q^c$ tail with its linear multiplicity. All bounds hold before gauge integration. For the physical squared norm use the original bounded clover row-norm product at zero spatial momentum. A centered time difference uses the two neighboring values of $u$. The same (4) then holds for each vacuum-normalized diagonal readout and its difference. This calculation isolates the spin of the measured valence line. The full sea remains in every squared norm.

Let $\lambda$ be the smaller of the two projected least eigenvalues at $t=N/3$ and let $Z_N$ denote the signed physical vacuum. The [positive-endpoint theorem](positive_endpoint_frequency.md) gives $N^{-1}\log\lambda\to-M/3$. Choose $J=\lfloor\eta N\rfloor$ with $0<\eta<1/6$. Relative to $\lambda$, the upper logarithmic error rate in (4) is at most $-2M\eta$. The exact two-history polynomial identities use $p_\sigma=(c_2+\sigma c_1)/2$ and the four plane diagonal norms as in the linked original readouts; each factor has bare bound $O_m(q^t)$ and each fixed time translate shares this rate. If only the two impure diagonal norms there are truncated as in (4), the raw two-product error divided by $(Z_N\lambda)^2$ has the same upper rate. By taking $\eta\downarrow0$ in slow diagonal stages the retained dressings can have length $o(N)$ and the relative error can still be smaller than every fixed inverse power. Their inverse $H^{-1}$ within a spatial slice and the intermediate $S^{-1}$ are kept intact.

## One explicit sufficient sign margin

For a fixed $0<\epsilon<1$, suppose that on the full physical measure at $t=N/3$, throughout the required positive endpoint tail, the two undifferentiated reflected norms obey

$$
 G_{-,BB}\le(1-\epsilon)G_{-,EE},\qquad
 G_{+,EE}\le(1-\epsilon)G_{+,BB}.                                         \tag{5}
$$

The left sides in (5) are exactly the original clover contractions of (2). The right sides use the original clover contractions of $S^{-1}$. By (2) of the frequency theorem, uniformly over these diagonal and full-current directions, $-\partial_0^cG/G$ differs from $\sinh M$ by a quantity tending to zero. Thus for all sufficiently large $N$,

$$
 -\partial_0^c(G_{-,EE}-G_{-,BB})\ge (\epsilon/2)\sinh M\,G_{-,EE},\qquad
 -\partial_0^c(G_{+,BB}-G_{+,EE})\ge (\epsilon/2)\sinh M\,G_{+,BB} .
$$

Also $-\partial_0^c p_\sigma\ge(\sinh M)p_\sigma/2$. Substitution into the exact two-projection identity for the original raw numerator $P$ yields

$$
 \frac{P}{Z_N^2}\ge\frac{\epsilon\sinh^2 M}{4}
          [p_+G_{-,EE}+p_-G_{+,BB}]\ge\epsilon\sinh^2 M\,\lambda^2 .       \tag{6}
$$

In the last step $G_{\sigma,EE},G_{\sigma,BB}\ge\lambda$ and $p_\sigma$ is the norm at the vector $(1,1)$, hence $p_\sigma\ge2\lambda$. There is a quantitative condition on the same four undifferentiated correlations that also guarantees regularity. Suppose the norm (as opposed to squared-norm) ratio of each impure plane to its partner is bounded by $r<\sqrt2-1$. Write $u_\sigma$ for the real inner product of the projected electric row with the full row in this reflected pairing at the physical time. For $t_0$ the norm ratio of the smaller plane to the larger and $x$ the real part of their normalized inner product, $|x|\le1$. In the minus and plus spin projections the respective electric fractions are

$$
 \frac{1+t_0x}{1+2t_0x+t_0^2}\ge\frac1{1+r},\qquad
 \frac{t_0^2+t_0x}{1+2t_0x+t_0^2}\ge-\frac r{1-r} .
$$

The first expression decreases in $x$, the second increases. Their sum bounds $u_-/p_-+u_+/p_+$ from below by $(1-2r-r^2)/(1-r^2)>0$. The denominator $p_\sigma$ in each is at least $(1-r)^2$ times its dominant squared norm, by the reverse triangle inequality. Polarizing the matrix relative derivative bound in the frequency theorem therefore gives $(\partial_0^c u_\sigma+\sinh(M)u_\sigma)/p_\sigma\to0$. Indeed its absolute numerator is at most $o(1)\sqrt{G_{\sigma,EE}p_\sigma}$ and this square-root ratio is uniformly bounded. The original identity for the undivided fitting determinant now yields

$$
 \liminf_N\frac{\widehat\delta}{2Z_N^2\sinh(M)p_+p_-}
 \ge \frac{1-2r-r^2}{1-r^2} .
$$

If both impurity ratios tend to zero, these fractions tend to $1$ and $0$, respectively, by the same formulas. Substitution in both independent products gives $P/\widehat\delta\to\sinh M$.

The two-site derivative estimates alone do not prove (5). In particular for the standard spatial Wilson energy one has $\|C^*v\|^2\le6\langle v,W_s v\rangle$: use Cauchy–Schwarz on the three directions and $\|(T_i-T_i^*)v/2\|^2\le2\langle v,(I-(T_i+T_i^*)/2)v\rangle$ for a unitary shift. This inequality bounds a derivative on a specified low-spatial-energy vector, but the physical projected clovers at either marked end need their own relative bound after the unrestricted gauge integral.

[stencil]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1c0e142/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
