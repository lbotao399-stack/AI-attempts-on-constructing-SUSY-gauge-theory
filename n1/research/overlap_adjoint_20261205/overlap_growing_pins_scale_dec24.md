# A comparison inverse on the length of one block

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C15, C17 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the retained body (1)](overlap_growing_pins_target_dec24.md),
[lift (1)–(6)](overlap_growing_pins_lift_dec24.md),
[integral (1)–(5)](overlap_growing_pins_integral_dec24.md) and
[distance (1)](overlap_growing_pins_distance_dec24.md)
through **48593f91c9189db7155d6442f0f524a2c586733e**.

## 1. An allowed interpolation

Keep $3\le b\le\beta^{\kappa/4}$. Allow in addition to $L_b$
a positive semidefinite real spin-independent operator $\Pi$
of norm at most $K_0/b$ for a fixed $K_0$. It is a sum of
disjoint blocks in the same $b$-cells, each measurable in
the links internal to its own cell. Use $L_b+\Pi$ in place
of $L_b$ in (2) of the body throughout this note.
The intended applications are the original $\Pi=0$ and
the actual interpolation between two consecutive widths below.
Constants may now depend on $K_0$.

Integral (1)–(5) still hold for this body, with all the fixed
pair tests there. Indeed this extra term preserves skewness
after multiplication by $C$, and it preserves reality and
the lower bounds on the Hermitian part. For weight
$e^{\alpha f}$ with $f$ one-Lipschitz and $4\alpha b\le1$,
subtract on each block the minimum of $f$ there.
The conjugation difference of $\Pi$ has norm at most
$2(e^{4\alpha b}-1)K_0/b$. Decrease the fixed coefficient in
$\alpha$ of lift (6) if necessary. The new difference on a
changed block has a deterministic entrywise bound
$2K_0/b$ on at most $144 b^8$ entries. Thus translation
(5) holds with $b^7$ in place of $b^3$ and its (4) with
$b^{27}$ in place of $b^{23}$. Since $27\kappa/4<3/4$ the
same maximum closes. In particular the proof needs neither
smoothness of $\Pi$ nor an inverse without comparison masses.

## 2. Smaller comparison masses

For the sharper length estimate take $P=0$, $M=\varnothing$
and write $\widehat B$ for the sites within distance $10b$
of $B$ defined in lift §1. On $B=\varnothing$ take
$\widehat B=\varnothing$. The simultaneous estimate in
integral (5) holds also for $\widehat B$ with a changed
constant, by the same counting with radius $14b+4$.
Introduce
$$
       V=t_b Q_b^T Q_b+\Pi+b^{-1}P_{\widehat B},\qquad
       L_s=D_m+V,\qquad G_s=L_s^{-1}C^{-1}.                          \tag{1}
$$
Here $s$ labels this comparison. In particular $\|V\|\le(4+K_0)/b$.
We prove
$$
        \|x\|\le C b\|L_s x\|                                        \tag{2}
$$
on every admitted field, including those with large rough
components.

First we claim
$$
 \|x\|\le C\big(b\|Dx\|+\|Q_bx\|+\|P_{\widehat B}x\|\big).            \tag{3}
$$
For any vector $y$ vanishing on $B$, the local-weight estimate
in [adaptive lift §2](adaptive_physical_block_lift.md) gives
$$
 \|y\|^2\le28 b^2\|Dy\|^2+4\|Q_by\|^2.
$$
All final cells inside split top cells carry zero input, and
the others contributing have size $b$. Take the multiplier
$\zeta=\min(1,d(\cdot,B)/b)$, or one when $B$ is empty.
Then $y=\zeta x$ works and
$\|(1-\zeta)x\|\le\|P_{\widehat B}x\|$.
Using the two-end exponential kernel bound for $D$ from
the Wilson contour in [translation §3](overlap_growing_pins_translation_dec24.md)
(or the single resolvent before differencing) gives
$$
 \|[D,\zeta]\|\le C/b,\qquad
 \|[D,\zeta](1-P_{\widehat B})\|\le C e^{-c b}.
$$
For the first inequality use the first absolute distance
moment in the row and column sums. For the second, nonzero
differences from such inputs cross at least $9b$ fine steps.
Apply the first estimate on $P_{\widehat B}x$ and the second
on its complement. Absorb $C b e^{-cb}\|x\|$ on the left
for large $b$. For the bounded remaining widths the same
local-weight estimate with all final cells gives
$\|x\|\le C(b\|Dx\|+\|Q_bx\|+b\|P_Bx\|)$,
since the projections in split cells are disjoint with
coefficients at most one before multiplication by $b^2$.
This proves (3).

Use $\|Dx\|\le\|D_mx\|$ by the circle, $t_b\ge 2/b$, and
$V^2\le(4+K_0)V/b$. Then
$$
 \begin{aligned}
 \|x\|^2
 &\le C\big(b^2\|D_mx\|^2+b\langle x,Vx\rangle\big)\\
 &\le C'\big(b^2\|L_s x\|^2+b\langle x,Vx\rangle\big)\\
 &\le C'\big(b^2\|L_s x\|^2+b\|x\|\|L_s x\|\big).
 \end{aligned}
$$
The quadratic inequality proves (2).
Using unit rough masses in this calculation would lose
the estimate on $V^2$.

## 3. Weighted row volumes

For every graph one-Lipschitz $f$ write
$L_{s,f}=e^{\alpha f}L_s e^{-\alpha f}$ with $\alpha=\delta_0/b$.
As in §1, including the tree projection and the Wilson
contour, $\|L_{s,f}-L_s\|\le C\delta_0/b$ for small $\delta_0$.
By (2) fix $\delta_0>0$ so $\|L_{s,f}^{-1}\|\le C' b$.
This uses the inverse norm, since the Hermitian part alone
would only give a length of order $b^2$.

Let $H_s=\operatorname{Re}L_s+b^{-1}1$. If $x=L_{s,f}^{-1}v$,
$$
 \|H_s^{1/2}x\|^2\le|\langle x,v\rangle|+C b^{-1}\|x\|^2.
                                                                    \tag{4}
$$
Hence $\|H_s^{1/2}L_{s,f}^{-1}\|\le C\sqrt b$.
Apply the same proof to the adjoint to get
$\|L_{s,f}^{-1} H_s^{1/2}\|\le C\sqrt b$.
Substitute $v=H_s^{1/2}w$ into (4). Its right side is at most
$\|H_s^{1/2}x\|\|w\|+C\|w\|^2$. It follows that
$\|H_s^{1/2}L_{s,f}^{-1}H_s^{1/2}\|\le C$.

For the covariant Laplacian $L$ in lift (3), put
$T_s=b^{-1}1+\zeta L\zeta$. It is real, positive and commutes
with $C$. The localized Wilson inequality, $\zeta P_B=0$,
and $\|[D,\zeta]\|\le C/b$ give
$$
 \begin{aligned}
 \langle x,\zeta L\zeta x\rangle
 &\le14\|D\zeta x\|^2+30(4096b^2)^{-1}\|x\|^2\\
 &\le28\|D x\|^2+C b^{-2}\|x\|^2,\qquad T_s\le C H_s,\\
 \|T_s^{1/2}e^{\alpha f}G_s e^{-\alpha f}T_s^{1/2}\|&\le C .
 \end{aligned}                                                       \tag{5}
$$
Only the last conversion uses $T_s$ commuting with charge.
For a fine coordinate vector $u$ at a site outside $\widehat B$,
$\zeta u=u$, so by lift (4) applied to $\zeta x$,
$$
 |\langle u,x\rangle|^2
 \le 2\sqrt{192}\,\langle\zeta x,(L+N^{-2})\zeta x\rangle
 \le 2\sqrt{192}\,\langle x,T_s x\rangle .
$$
Consequently $\|T_s^{-1/2}u\|$ is bounded by a constant there,
and by $\sqrt b$ everywhere. Any retained row of norm at most
$C/\sqrt b$ costs only a constant. This separates the fine
coordinate loss according to the actual rough sites.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
