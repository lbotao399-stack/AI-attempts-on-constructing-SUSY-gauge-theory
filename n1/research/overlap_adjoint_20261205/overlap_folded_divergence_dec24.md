# The full derivative on the support of the original gauge integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 at C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the masks, representatives and velocities (1)–(6)](overlap_folded_patches_dec24.md)
at **7e28077015cf0589e6b0687f818d2b998e86a55c**,
[the two children](overlap_folded_depth_dec24.md) at
**b1cfa4f32916622cd846b92ce611b3d7d0aeab85**, and
[the transport identity (3)](overlap_folded_transport_dec24.md).

For a cutoff parameter $0\le p\le1$ write
$$
 R_p=F-\mathcal V_p E_{\rm tot}
       +\beta^{-1}\left(\operatorname{div}\mathcal V_p+
        \mathcal V_p\log\prod_{f\ {\rm faces}}w(U_f)
                                      +p\,\mathcal V_p F\right).
$$
For each first-type step use its auxiliary flat constant
$\beta^{-1}J_x(1)$ from depth (1). This is independent of
$x$ by translation. Let $c(p)$ be $V$ times the sum of these
constants over all such steps, counting incoming families
and intervals separately. We prove on the positive support
$$
 \boxed{\displaystyle
    |R_p-c(p)|\le C\ell^C
       \big(V\beta^{-3-3/10^8}+\beta^{-1/50}J(1)\big).}             \tag{1}
$$
Here $J(1)$ without a site subscript is the count of rejected
boxes in patches §1, distinct from the value $J_x(1)$.
All derivative estimates below are uniform in $p$.
We may absorb $C_L V\beta^{-L}$ for any chosen large $L$
in the first error. A polynomial in $\ell$ number of bounded
contributions is included in $C\ell^C$.

## 1. The directional derivative of the gauge energy

Take one incoming family $G$ at length $d$. For interval $I$
with endpoints $t_-,t_+$ and $k=\max(d,r)$ the exact identity
in auxiliary links is
$$
 \nabla\mathcal K_I G_x\cdot\nabla E_{\rm tot}^{\rm aux}
                =G_x\circ\Phi_{t_-}-G_x\circ\Phi_{t_+}.             \tag{2}
$$
This is the sign of [gauge heat (7)](overlap_thermal_flow_heat_dec24.md).
The actual energy derivative at a bond in $M_B$ equals the
auxiliary derivative there since the incident faces are
internal to $Q_B$. The missing terms outside $M_B$ in the
auxiliary sum cost $O_L(\beta^{-L})$ per anchor by patches
§3, since each energy derivative is bounded independently
of the period. Thus
$$
 V_I(G)E_{\rm tot}=[G\circ\Phi_{t_-}]_k-
                         [G\circ\Phi_{t_+}]_k+O_L(V\beta^{-L}).
$$
The brackets include exactly the same mask and box field
on both sides of the interval.

Sum in increasing time. The bracket at the left end is
$[G]_d$. Between consecutive intervals with the same $k$
the common endpoint cancels. If the length changes, then
the smaller label is $k=r\ge d$, the next one $2k$, and
the common time is $k^2$. At each site with both masks
one, patches §3 gives agreement up to $O_L(\beta^{-L})$:
the expression $G_x\circ\Phi_{k^2}$ has length $k$.
If either mask differs from one, each retained reading
is bounded in absolute value by
$$
                          C\ell^C q_0^2/k^3
$$
by the proof of depth (6) with $k$ replacing $T$. Both
active patches have the required length-$k$ condition.
Each affected smaller or larger box accounts for at most
$C\ell^{24} k^4$ sites. This costs at most $C\ell^C T q_0^2$
per failed box, bounded by $C\ell^C\beta^{-1/50}$.
The right endpoint at $T^2$ costs $C\ell^C V q_0^2/T^3$
even with its mask, by depth (6). Consequently
$$
        \sum_{I\ {\rm intervals}} V_I(G)E_{\rm tot}
                   =[G]_d+\text{error bounded as in (1)}.         \tag{3}
$$
The cancellation through all $r\le d$ here uses a common
length-$d$ mask throughout. A bound on a single short-time
reading on a rejected length-$d$ box was not required.

## 2. Divergence and collar

For the rest of the calculation fix $G,I,k$. In the
right-translated axes divergence is the sum of the
component derivatives: each constant axis has Haar
divergence zero by left invariance. The derivative of the
mask in $\beta^{-1}\operatorname{div}V_I(G)$ costs, per
box on its transition,
$$
      C\ell^C\beta^{-1}\frac{\sqrt k}{q_0}
                         A\frac{q_0}{\sqrt k}
          \le C\ell^C\beta^{-1+9/50000} .
$$
Use patches (1),(6). Such boxes are counted by $J(1)$.
For all remaining terms of the divergence, patches §3
permits differentiation on the unique central copy,
restoration of the full auxiliary sum and hence the bracket
$$
                  \beta^{-1}[\Delta_{\rm Haar}\mathcal K_I G]_k
                                                                    \tag{4}
$$
up to $O_L(V\beta^{-L})$. In particular the Laplacian
of the mask does not occur in the velocity prescription.

At a moving bond the true logarithmic collar derivative
differs from the degree-twelve approximation of
[force §1](overlap_folded_force_dec24.md) by at most
$C q_0^{12}$. Indeed all incident faces have chord at most
$2q_0$ there. The replacement costs at most
$C\ell^C V\beta^{-1+9/50000}q_0^{12}$ by (6) of patches,
already within (1). On the central copy the polynomial
collar force is the same on the two lattices. On the
remaining auxiliary links it is bounded in the passing
frame. Restoring the omitted sum as in §1 gives
$$
                     \beta^{-1}[B_{\rm c}\cdot
                                       \nabla\mathcal K_I G]_k      \tag{5}
$$
within the same errors.

## 3. Differentiating the physical tilt

For each $h\le T$ in $F$ let $F_h$ be the corresponding
masked seed sum. Split $\nabla F_h$ into the derivatives of
the masks times the scalar readings and the derivatives
holding the masks fixed. The first part paired with
$\beta^{-1}p V_I(G)$ costs at most
$$
    C\ell^C \beta^{-1} \frac{\sqrt h}{q_0}\,
            (h q_0^2)\,\beta^{9/50000}q_0
            \le C\ell^C \beta^{-2+9/50000+3\alpha/2}
                                                                    \tag{6}
$$
per transitioning box. Indeed its seed sum is bounded by
$C\ell^C h q_0^2$ by the radial estimate of patches §2,
and patches (1),(6) apply. This is within (1).

Write $b_{h,e}$ for the derivative at bond $e$ holding
all masks fixed. Then
$$
                    |b_{h,e}|\le C\ell^C h^{-3}.                   \tag{7}
$$
For each box with start of $e$ in $M_B$, apply scales (1)
to the seed with the indicator of $B$ and with its unweighted
estimate. There are at most $3^4$ such boxes. Contributions
of other boxes and of noncentral derivatives are negligible
by patches §3. Only boxes with $e$ internal to $Q_B$ enter
the derivative at all.

At a given length $l$ call a bond affected when its start
is in $M_B$ for at least one length-$l$ box counted by
$J(1)$. There are at most $C\ell^{24}l^4$ affected starts
per such box. For a bond not affected at $h$, all the masks
in the central part of the preceding calculation are one.
On any passing patch of length $k\ge h$ containing its start
in $M_B$, one then has
$$
        b_{h,e}=B_{h,e}(U^B)+O_L(\beta^{-L}).                       \tag{8}
$$
Indeed restrict anchors in the derivative to distance
$D_h/4$ of $e$. Their own length-$h$ boxes have the start of
$e$ in their threefold enlargements. These anchors and $e$
are a distance greater than $D_h/2$ from the boundaries
of both fields. Compare each reading by patches §3, then
restore all auxiliary anchors using locality. This yields
the derivative of the **full** auxiliary band at $e$.
The same argument with $V_{x,e}$ in place of the seed
derivative proves that at a bond not affected at $k$,
on a passing patch $B'$ of length $h\ge k$ with start of
$e$ in its $M_{B'}$,
$$
      V_{I,e}(G)=\sum_{y\ {\rm auxiliary\ sites}}
                  V_{y,e}(U^{B'})+O_L(\beta^{-L}).                 \tag{9}
$$
These comparisons use equality of the original links in
the intersecting boxes, including the gauge at the bond.

For $h\le k$, apply (8) separately to every contributing
length-$k$ velocity at each unaffected bond. At affected
bonds bound both readings by (7) and force (2), and the
velocities by $C\ell^C A/k$. The total error per failed
length-$h$ box is at most
$$
        C\ell^C\beta^{-1} h^4 h^{-3} A/k
                          \le C\ell^C\beta^{-1+9/50000}.           \tag{10}
$$
Thus holding the tilt masks fixed gives
$\beta^{-1}p[B_h\cdot\nabla\mathcal K_I G]_k$ to the
required accuracy, again using locality outside $M_B$.

For $h>k$ sort the products by the start of the differentiated
bond instead of the old anchor. Compare with
$\beta^{-1}[J_h]_h$, using [scales (6)](overlap_folded_scales_dec24.md).
At a bond unaffected at both lengths the mask of the
length-$h$ box containing the start is one. Use (8) at
equal lengths $h$ and (9) at $k\le h$ in this same box.
For affected bonds both the physical and the proposed
auxiliary product are bounded by $C\ell^C A h^{-3}/k$
before multiplying by $\beta^{-1}$, even if one vanishes.
Charge the union of the exceptional starts using $C\ell^{24}h^4$
or $C\ell^{24}k^4$ per failed box. The larger bound per box is
$$
             C\ell^C\beta^{-1} A h/k
                       \le C\ell^C\beta^{-1+9/50000+\alpha}.       \tag{11}
$$
This also lies within (1). These estimates account for
arbitrarily different choices of which neighboring masks
are in transition, with no independence assumption.

## 4. Cancellation by generation

Equations (4),(5),(10) give $\beta^{-1}[J]_k$ of scales
§2 after summing the shorter forces inclusive of $k$.
Equation (11) supplies all the other children with their
brackets at their own lengths. In replacing the term
$\beta^{-1}[J]_k$ by its centered child and the unrestricted
constant $V\beta^{-1}J_x(1)$, the error per rejected box is
at most
$$
               D_k^4\beta^{-1}|J_x(1)|
                       \le C\ell^C\beta^{-1/50}
$$
by depth (2). All signs are positive on this side of the
recursion. For each generation its negative in (3) cancels
the previous positive centered children. At generation zero
it cancels $F$. Only centered terms of generation $n$ remain
with positive sign. Each is bounded by $C\ell^C V\beta^{-7/2}$
by depth (2) and $d^{-4}w_d(1)\le2$ at every length.
The remaining constants give precisely $c(p)$. Summing the
bounds proves (1). No absolute trace estimate on the low
interacting modes of a failed box was used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
