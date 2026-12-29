# Transport of the stationary odd coefficients and the critical product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use [Square (1)–(7)](overlap_window_square_dec29.md),
[Rotation (2)–(9)](overlap_window_rotation_dec29.md)
and [Mass unit (1)–(7)](overlap_window_mass_unit_dec29.md)
on the same increasing schedule, under their analytic hypotheses,
including those of [November §§7–16, 48 and 118–120](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
We use the following single-mark rules on the actual fitted
massless overlap integral.

* [Residue (3)–(5)](overlap_window_residue_dec28.md),
  [Odd §§1–3](overlap_window_odd_dec28.md),
  [Return §§2–4](overlap_window_return_dec28.md),
  [Product (1)–(9)](overlap_window_product_dec28.md).
* [Interval §§2–3](overlap_window_interval_dec28.md),
  [Mesh (1)–(3)](overlap_deletion_wave_dec28.md),
  [Regular (1)–(2)](overlap_channel_regular_dec27.md),
  [Step §§1–3](overlap_schedule_step_dec26.md).
* [Rectangular (5)–(7)](overlap_occupied_determinant_dec24.md),
  [Birth §2](overlap_division_birth_dec25.md),
  [Thread §§1–2](overlap_window_thread_dec28.md),
  [Local §2](overlap_division_local_dec24.md),
  [Linear §§2–3](overlap_division_linear_dec24.md).
* [Stationary history §§1–3](overlap_schedule_stationary_dec26.md),
  [Spin history §§1–4](overlap_schedule_bands_dec26.md),
  [Match §§1–3](overlap_window_match_dec25.md),
  [Mixed §§1–3](overlap_occupied_mixed_dec24.md).

## 1. The actual operator on one mark

At $s+1\to s$ keep $j=J_{s+1}$, $L=L_{s+1}$,
$g=x_{s+1}^{-1/2}$. Use the scale polynomials of Step §1 and
the delays of Mass unit (3). Write $S_s$ for the weak-radius
factor unless the argument of a rectangular row is indicated.
To avoid confusing the two, write $A_s$ for the original row
including the wave $e^{z_s/2}$, and $T_s=e^{z_s/2}T_s^0$
for the rotation average of Rotation §3 with the same wave.
Use $X_s$ for the unmasked raw summand on either Weyl block
and $\mathcal L_s$ for the actual one-label integration in
Odd §1 with an indicated multiplier on its free index.
Use the norm of Thread with six normalized derivatives,
two moments, cover exponent two, divided by $h_s$ for the
one index, including the value norm of exceptional increments
and the separate raw summand. Keep the input tests on their
old supports, enlarging for joining only. In this note
$P_s=P_s^\natural$ denotes the two-frequency test of Residue
(3) and $Q_s M=M-(P_s M)X_s$ is the complementary projection.
These symbols do not refer to the mesh denominator in Step.

With the finite additional choices below, for $V=A_s,T_s$,
$$
\begin{aligned}
 P_s X_s&=1,\qquad
 \|\mathcal L_s(V)M\|\le L^{1/32}\|M\|,\\
 \|Q_s\mathcal L_s(V)M\|
     &\le \tfrac12 L^{-3/4}\|M\|\quad(P_{s+1}M=0),\\
 \|P_s\mathcal L_s(V)M-P_{s+1}M\|
     &\le S_s^{-1/2}\|M\| .                                        \tag{1}
\end{aligned}
$$

Here are details on extending Odd (1) to these constants and
supports.

1. For the original path use the principal counts of Interval
   §3. Spin history gives $C_j L^{-3/2}$ for an end and another
   $L^{-1}$ on a difference. The open count cancels $L^{3/2}$.
   On a zero short reading use the telescoping difference to
   the **observed child** of Linear (2)–(3) before summing
   offsets, including the raw component on the same free
   band. One nonconstant direction costs $C_j/L$ by Linear
   (4). Higher odd degrees use at least two further open or
   contracted slots, with their slot weight. For the
   projection comparison in Residue (4) use the incoming
   weight $h_{s+1}$ and its own short cutoff
   $\lceil L(j)^{1/3}\rceil$. The tail costs
   $C_j e^{-\lceil L(j)^{1/3}\rceil/2}$, higher degrees
   $C'_j h_{s+1}^{-2}$ with the Gram constant fixed before
   $h$, and the mesh error $C'_j/n_{s+1}$. They can be put
   below $1/L$. The projection norms on either side are
   bounded by pre-ratio constants by the same Gram argument.
   At a weight ramp use $h_{s+1}$ in the absolute majorant
   and $h_{s+1}/h_s\le2$ on the free index. Thus one can
   choose $L(j)$ for the first two inequalities with slack.
2. Subtract the original path from the new measured row,
   including its wave. On the regular principal read the
   correction and all needed scaled derivatives gain $p_s g$
   by Rotation §3. The displacement of a child can now be
   $C'_j R$, $R\le(\log x_s)^{3/4}$. This costs at most
   $C'_j(1+R)^{C'_j}$ for the extra site sums, the two
   moments and the weights of every derivative direction.
   The enlarged support still uses a bounded number of
   radius-$b_s$ rectangles. With a nonprincipal occurrence
   use the full hit bound in Local (3), the original
   compulsory flag, changed-mask or tail estimate and the
   derivative bounds of Rotation §3. An additional small
   vertex has gain $p_s g$ after the distinguished hit.
   An assigned failure on an exceptional input still has
   its own seed and uses just the value norm. The correction
   is absent on a failed block. On separated terms its
   fixed-order absolute bounds are polynomial and absorbed
   by the seed or tail estimates. Thus
   $\|\mathcal L_s(T_s-A_s)\|\le p_s g$ after enlarging
   $p_s$. This proof uses the nonconstant derivative
   estimate only on the correction. Charging the growing
   displacement on the leading path would lose the first
   two inequalities.
3. For the last inequality in (1) use the **full** flat
   comparison of Odd §3. To record the rate, write
   $b=b_{s+1}$ and let $C'_j$ increase a fixed number of
   times. Before the flat transfer error of Residue (5),
   the coefficient of $\|M\|$ is bounded by
   $$
   \begin{aligned}
     &C'_j(1+b)^{C'_j}/S_{s+1}+p_s g
       +p_s e^{-c'_j b}\\
     &\qquad +p_s g^{-C'_j}
                       \exp[-c'_j S_{s+1}^2/(1+b)^{C'_j}].
   \end{aligned}                                                     \tag{2}
   $$
   Indeed the nonprincipal terms use precisely the extra
   hit, long attachment or compulsory gain in item 2 and
   Local §2. For the principal singleton truncate both
   input covers and attached lengths only above $(1+b)^2$
   by the spare exponents. On the remaining regular lists
   at output identity, movement of an arbitrary input
   coefficient along the noise segment pays
   $g/t_{s+1}=1/S_{s+1}$ with polynomially many coordinates.
   The expected maximum of the unit Gaussian coordinates
   on this list is bounded by their sum of first absolute
   moments. Exiting the segment of Odd §3 gives the last
   term of (2). Kernel changes on the other factors use
   unscaled smooth derivatives, costing $p_s g$. Keep the
   other slot and send gains when varying one factor to
   sum over the degree. The wave and the input interaction
   are covered by Regular (1). At flat output the regular
   copies used to change placement cancel in their sum,
   exceptional output vanishes, and all contractions of
   the flat transfer are retained. In particular no
   $h^{-2}$ or fixed cover tail is dropped in this step.
   For Residue (5) the principal factor is now
   $L^{-1}h_L(p/L)^{2(J_{s+1}-1)}$. Spin history (2)
   gives the same principal slope, with the **exact**
   incoming frequency $p/L$, and the other aliases cost
   $C'_j/n_s$ after right amputation. The tail bound
   (2) plus this last cost is at most $S_s^{-1/2}$
   by Regular (2) and $n_s\ge x_s^{16}$ of Mesh §1.
   This proves (1) for both rows.

## 2. The stationary terms that must be transported

For each level construct the projected stationary coefficient
of the **difference** between the entire changed product above
that level and its original product. Both begin with the raw
letter at $N$ and use zero waves, with no gauge fluctuations.
Use the prescribed stationary transfer on the ket throughout.
Call the linear and quadratic Taylor terms of the difference
$F_s(B)$ at coarse field $B$. There is just one open slot.
At the bare end $F_N=0$. At the flat point the difference
vanishes on every level, since the two products then agree.

More explicitly use $\mathcal L_s^{\rm tree}(V)$ for the one
open application of Rectangular (7) at specified fine and
coarse fields with the free index multiplied by $V$.
The unperturbed scalar and graph are taken out as in Return
§2. On a raw input use Birth §2 before projecting. If $S$ here
is the original rectangular row without the wave, form the
one-slot function
$$
 F(a,B)=\mathcal L_s^{\rm tree}(T_s^0-S)X_{s+1}
                +\mathcal L_s^{\rm tree}(T_s^0)F_{s+1}(a) .         \tag{3}
$$
The first two stationary terms of (3) are $F_s(B)$.
The original part of the finer letter was moved as a whole
by Product (2). No contraction between two odd marked
letters occurs. The linear and quadratic terms in (3)
are sufficient since $F_{s+1}(0)=0$. In particular the
second derivative of the stationary argument of
$F_{s+1}$ must be used. It is included in this recursion.

Here are uniform bounds for these jets. Use the rates
$\nu_s$ and the two-moment exponential sums of Mass unit §2.
One can compute first in ordinary link arguments on the
centered stationary representative. For order $k=1,2$ the
coefficient of the inherited order $k$ has the following
factors.

* The measured row at zero has absolute sum $L^{3/2}$.
  The output open kernel costs $C_j L^{-3/2}$ in the
  two-moment sum, and the bounded displacement in coarse
  units uses the original flat paths.
* Each of the $k$ linear stationary arguments costs $C_j/L$
  by [Covariance §4](overlap_deletion_covariance_dec28.md).
  Frame or projection derivatives always hit a lower
  incoming order. The new length is at most
  $C_j+C l/L$ plus the new displacements. The old
  weight pays the length $C l/L$ as in Mass unit §2.

Thus the homogeneous factor is at most $C_j L^{-k}$.
The forcing at order one uses the derivative of the
measured difference and the flat open kernel. At order two
the forcing uses that same difference through two derivatives,
the first derivative of the open kernel, the already bounded
first jet and the quadratic stationary link or frame terms.
In a term with the first incoming jet one also differentiates
the full measured multiplier. The displacement of the new
correction costs $C'_j(1+R)^{C'_j}$ including the moments,
and its exponential costs at most
$\exp(C'_j\nu_s R)\le 2$ after delay. The derivatives of
the open factors have the fixed-ratio exponential bounds of
Spin history, including the inverse derivative on the
displacement. The products are joined at the free root or
the incoming slot, so their absolute sums are bounded by
products of the rooted sums. Taking $C_j/L<1/4$ for the
homogeneous factors and applying (3) of Mass unit successively
gives bounds $C S_s^\eta$ on these two jets for any specified
small positive $\eta$. This argument does not iterate a
fixed support radius or a polynomial loss per step.

For the realization $\widehat F_s$ transport the slot to
the assigned root and use the two orders of based curvature
completion of Match §1. The linear coefficient annihilates
gradients by covariance and the flat zero. After subtracting
its actual transported completion the quadratic difference
annihilates a gradient in either argument by differentiating
both endpoint laws. Projecting on evaluation preserves the
two matched jets, since the prescribed family is projected
including its derivatives. The axial paths cost fixed powers
of length paid by one more rate decrease. Cut at $\delta'_j b_s$
and retain a common good neighborhood, with signed lifts
on the open indices. The Taylor errors cost at most $x_s^{-10}$
after delay by Mass unit (3). The resulting regular array
obeys
$$
           P_s\widehat F_s=0,\qquad
              \|\widehat F_s\|\le p_s x_s^{-1/2}.                  \tag{4}
$$
The first equality is exact since every term contains
a curvature vanishing at flat links. For the second use
the weak factor in value or in a normalized derivative
as in Rotation §3. No slot-free correction to the
coefficient is possible by parity.

## 3. Reading a single covariance

Let $U_s=\mathcal L_s(T_s-A_s)X_{s+1}$ and use the
same cover, first-order gauge covariance and $F$ of (3).
With $F_1,F_2$ its homogeneous terms in the conditional
fluctuation at $B=0$ and $W_1$ the first term of the
unmarked occupied exponent in Return (2), form
$$
              D_s^{\rm odd}
             =\langle F_2\rangle+\langle F_1 W_1\rangle .          \tag{5}
$$
The source is on the left and is stripped off after taking
the even product. The second term includes its three slots.
Restore transports, signs and a common mask on the flat
tensors as in Return §3, giving $\widehat D_s^{\rm odd}$.
No constant reading is changed. The following estimates
hold, with $\varphi$ the normalized real Weyl trace as in
Return §1:
$$
\begin{aligned}
 &\left\|U_s+\mathcal L_s(T_s)\widehat F_{s+1}
        -\widehat F_s-\beta_{s+1}^{-1}\widehat D_s^{\rm odd}
                 \right\|\le x_s^{-5/4},\\
 &\|\widehat D_s^{\rm odd}\|\le C S_s^{1/32},\qquad
     \left|\varphi(P_s\widehat D_s^{\rm odd})-\delta_s\right|
                          \le x_s^{-2}.                            \tag{6}
\end{aligned}
$$

For the first line, apply the Taylor subtraction of Return
§§2–3 to the **sum** of the two marked inputs in (3).
The unmarked displacement, gauge step and all fitted numbers
are the same. On the common chart the order-zero marked
coefficient is zero. The conditional first moment at flat
output is zero. At variable output its stationary terms
are exactly §2. Through joint degree two the conditional
second moment and the covariance with the first exponent
give (5). A mixed linear fluctuation and background has
zero Gaussian average. The contracted classical cubic
against the linear term vanishes by the color covector
argument of Mixed §1, as does the mean contribution from
a change of slice. The linear response on the stationary
branch is independent of the forest by the rooted
transformation in [Stationary §2](overlap_occupied_stationary_dec24.md).
It can therefore be subtracted before the covariance over
tags, including where the enlarged reads intersect.
The unmarked corrections in Regular (1), wave included,
have only their product with a varying mark here, at cost
$p_s g^3$. In particular the flat transfer of a nonzero
unmarked increment cannot multiply a constant part of (3).

The derivatives of (3) through order eight on the common
chart have polynomial bounds by the preceding construction,
including the old curvature representatives at $s+1$.
Through six normalized derivatives the remaining Taylor
terms cost $p_s g^3$, using three weak factors on three
or more derivatives and ordinary Taylor remainder on
the others. For higher connected terms use the disk of
Return §3 with one distinguished occurrence. Its polynomial
cost now includes only the additional finite sums in
Rotation §3 and §2 above. The unmarked comparison remainders
of Mass unit (5) cost at most $p_s x_{s+1}^{-11/8}$.
Changed supports, interior profiles, forced lists and
long paths have the same bounds as in (2) for the seed
and omitted-length terms, with the prescribed Taylor tails
of Mass unit (3). In particular one keeps the entire
signed remainder of a changed mask. Restoring the
transports of (5) varies its coefficient by $p_s g$
before the inverse coupling. This gives the first line
of (6) by Step (4). For the norm in the second line
sum first from the marked root to the hit, then over
the exponentially summable conditional covariance,
then over the unmarked factor at that hit as in Return
§2. This uses the jets of §2 without a weak-direction
loss. The fixed position moments and cutoffs are paid
by (3) of Mass unit with the exponent budget split as
in its §2.

To identify the last reading in (6), use the finite
two-source calculation of Return §4 with one changed
letter and the original output letter on the left.
Moving the original output letter through the ket gives
the unchanged right end in Square (3). Before the one
conditional average, the changed letter from the finer
levels is exactly the original raw alternative plus
the two jets in (3), by Chain (4) on the whole finer
tree. Thus the difference is that of the entire two
products of Square §1, including their finer variations.
The empty scalar derivative vanishes by color and the
constant numerator is zero. Evaluating after integration
instead gives (5) on the flat reference. The sign in
Residue (3) puts the changed slot first. Internal
contractions in the three-slot term are included in
the test.

In taking the cover reading of (5) one may approach
zero along the diagonal as on the real mesh. After right
amputation an external contraction is a regular end
plus a regular term times $K_0^{-1}$, so its limit is
independent of the direction. The single remaining
internal pair costs $C'_j(1+|k|^{-1})$, its derivative
$C'_j(1+|k|^{-2})$ by Spin history. The same mesh cell
sum as in Return §4 therefore has error at most
$C'_j(1+b_s)^{C'_j} S_s^{1/16}/n_s$, in addition to
the Taylor tail of §2. This is below $x_s^{-2}$ after
delay by Mesh §1. The passage to the cover was made
on this local output, so no constant depending on the
length of the finer product in Square §3 enters (6).

## 4. Resetting the raw letter

Use the exact recursion of Product (2)–(4). At $N$ put
$E_N=0$. On descending set
$$
\begin{aligned}
 Y_s&=U_s+\mathcal L_s(T_s)E_{s+1},&
 D_s&=1+P_sY_s,\\
 V_s&=D_s^{-1}T_s,&
 E_s&=D_s^{-1} Q_sY_s .
\end{aligned}                                                       \tag{7}
$$
Here $E_s$ is the error of a **single mark**. The identity
$X_s+E_s$ for the resulting insertion follows by moving
the raw $A_s X_{s+1}$ through the entire ket first, as in
Product (2). In particular $P_sE_s=0$. The matrices $D_s$
are deterministic and quaternionic on each measured Weyl
block by the two signs in Residue (3) and Rotation §3.
No commutation of a spin-dependent matrix through a finer
measured row was used.

We claim that on the upper product
$$
\begin{aligned}
 \|E_s-\widehat F_s\|&\le S_s^{1/8}/x_s,\qquad
                \|D_s-1\|\le S_s^{1/8}/x_s,\\
 \left|\log\|D_s^{-1}\|+
                 \delta_s/\beta_{s+1}\right|
                       &\le \frac{1}{x_s S_s^{1/4}} .             \tag{8}
\end{aligned}
$$
Indeed $E_{s+1}-\widehat F_{s+1}$ has zero test.
Using (1), (4) and (6) gives
$$
 \left\|P_sY_s-\beta_{s+1}^{-1}P_s\widehat D_s^{\rm odd}\right\|
 \le C_j x_s^{-5/4}
                + S_s^{-1/2} S_{s+1}^{1/8}/x_{s+1} .
$$
The projection bound can be put below $S_s^{1/128}$.
Thus $D_s-1$ has the asserted bound and the inverse
exists. In $Q_sY_s-\widehat F_s$ the incoming error
has multiplier at most $L^{-3/4}/2$. All forcing here
is at most $C_j(S_s^{1/32}/x_s+x_s^{-5/4})$. Multiplying
by $D_s^{-1}$ costs at most two. The additional
$(D_s^{-1}-1)\widehat F_s$ costs at most
$2p_s S_s^{1/8} x_s^{-3/2}$. These bounds close
the first line by induction. By the exact quaternion
norm identity of Product §2 the logarithm differs from
$-\varphi(P_sY_s)$ by at most $C\|P_sY_s\|^2$. Use
(6) and the preceding error bound to get the second
line of (8). Without subtracting (4) before the
zero-test estimate, the factor $S_s^{-1/2}$ alone
would not justify (8).

## 5. Uniform comparison above an arbitrary change level

Write $M_{l,u}=a_l/a_u$. For fixed retained level $l$,
$u\ge l$, use $B_{l,u}=A_l\cdots A_{u-1}$. We now
obtain simultaneous comparison rows $T(u)$ on this
same history, including $T(N)=B_{l,N}$. For every
$\epsilon>0$,
$$
       \boxed{\displaystyle
        \|T(u)\|\le C_{\epsilon,l}\sqrt{q_N}\,
                                            M_{l,u}^{\epsilon}}      \tag{9}
$$
on every draw, in the mass unit of (1) of Mass unit.
The signed difference has the following stronger
single-mark estimate at intermediate levels $l\le k\le u$,
where the lower factors are the original ones:
$$
         \|\text{single difference at } k\|
                          \le C M_{k,u}^{-3/4}.                    \tag{10}
$$

First, for $V_u\cdots V_{N-1}$ use (8) and the norm
of the sampled row in Rotation §3. Including the wave,
the logarithm of the squared norm of each step times
its length ratio is bounded by
$$
   -\frac{2(b_{X,s}+\delta_s)}{\beta_{s+1}}
     +w_s^{\rm pole}-w_{s+1}^{\rm pole}
                    +\frac{C}{x_s S_s^{1/4}}
$$
by Mesh (1). For a zero matrix use the multiplicative
inequality. The same wave and $u_s$ work on both
blocks. The last term is summable by the integral
test with variable $\log x_s$. Apply Rotation (9),
telescope the bounded wave readings, and use (2) of
Mass unit. This gives
$$
 \|V_u\cdots V_{N-1}\|^2
 \le C\frac{q_N}{a_u}
        \exp\left(\sum_{\substack{r\le s<u\\\mathrm{steps}}}
                     \frac{u_s}{\beta_{s+1}}\right).               \tag{11}
$$
Here $r=r_3=0$ for the stated starting orders. Each
$u_s/\beta_{s+1}$ is bounded by $C S_s^{1/16}/x_s$
in absolute value by Mass unit §4, and $|z_s|$ by
Regular (1). Both bounds tend to zero uniformly in
the final depth. Since $\log L_{s+1}$ is bounded
below, the exponential in (11) and the exponential
of the sum of $|z_s|$ from $l$ to $u-1$ together
cost at most $C_{\epsilon,l} M_{l,u}^{2\epsilon}$
for every $\epsilon>0$. Also
$\|B_{l,u}\|^2\le M_{l,u}^{-1}
 \exp(\sum_{l\le s<u,\ \mathrm{steps}} |z_s|)$.

For the lower matching start $H_u=1$, $F_u^{\rm err}=E_u$
and run Product (7) down to **the retained level**:
$$
 \begin{aligned}
 F_k^{\rm err}&=Q_k\mathcal L_k(A_k) F_{k+1}^{\rm err},\\
 H_k&=H_{k+1}+P_k\mathcal L_k(A_k) F_{k+1}^{\rm err}.
 \end{aligned}
$$
By (1), $\|F_k^{\rm err}\|\le M_{k,u}^{-3/4}\|E_u\|$,
and $\|H_l-H_k\|\le C M_{k,u}^{-3/4}\|E_u\|$ by summing
the second line with the zero-test estimate. The bound
on $E_u$ in (4), (8) is small uniformly after delay.
Use
$$
             T(u)=B_{l,u} H_l^{-1} V_u\cdots V_{N-1} .
$$
The norm of $H_l^{-1}$ is at most two. It commutes
with the lower spin-blind rows. The difference at $k$
is $(1-H_l^{-1}H_k)X_k-H_l^{-1}F_k^{\rm err}$. Both
pieces separately obey (10), and (11) proves (9).
All estimates hold simultaneously for every $u$,
without choosing a power of $N$ for the change level.
For $u=N$ the upper product is empty and the reset
is the identity. This fixes the endpoint exactly.

The construction has controlled one marked letter.
A product of the estimates (10) would not bound
insertions already joined in an earlier integration.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
