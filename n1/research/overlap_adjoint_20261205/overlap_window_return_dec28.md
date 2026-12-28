# The change of a single measured row to first order in the covariance

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **cd36b96eccf16b04fd14917f0f85f0bef47785a0**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Vacuum §2 (9)](overlap_order_vacuum_dec26.md),
blob **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
Use the fixed four-box scheme and fixed odd $L$, at each fixed
selected physical period $d$, throughout the chosen sequence
$N=N_j$ after its onset. All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Odd (1)](overlap_window_odd_dec28.md)
  **bece035261b49dfe6869f1fc7a34ea21c4510a37**.
* [Residue (1)–(5)](overlap_window_residue_dec28.md)
  **e08b59dfaa21e4ccb333578842df85f11ac1c89e**.
* [Isometry (1)–(5)](overlap_window_isometry_dec28.md)
  **e5e39506ee4c2425cce3bf2e9c3134696f238e59**.
* [Thread §§2–4](overlap_window_thread_dec28.md)
  **9dd6cd74c44df61fbc8a841018c1d9833b64a798**.
* [Chain (4)](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Rectangular (3)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Mixed §§1–3](overlap_occupied_mixed_dec24.md)
  **0acf56e684731b3bb5b6cabfb00e02c4c1bd8326**.
* [Components §§1–5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Birth §2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Local §2](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Tree §§3–4](overlap_window_tree_dec25.md)
  **002b3d6d8e26d18537b122bae1a9df1d572a4d68**.
* [Loop §§1–3](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.
* [Match §§1–4](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Running §§1–3](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Mesh §3](overlap_deletion_wave_dec28.md)
  **fd21d7e773e1489b33df07043e00ae9acc23fa50**.

## 1. The actual difference

Keep the two matrices $A_j,T_j$ of Odd §1 and
the original fitted step on the density. In this
note $X_j$ in the mark space denotes the unit raw
alternative on a fixed Weyl block. Write
$$
      U_j=\mathcal L_j(T_j-A_j) X_{j+1},\qquad
      \varphi(B)=\tfrac12\Re\operatorname{Tr}_{\rm Weyl} B
$$
for an array and the real part of a quaternion,
respectively. The color identity is suppressed in
$\varphi$. For $j$ tending to infinity, uniformly
in the finer starting level $N$, we claim
$$
 \begin{aligned}
       \|U_j\|&\le C_{L,h}/x_{j+1},\\
       \varphi(P_j^\natural U_j)
           &=\delta_j/\beta_{j+1}+o(x_{j+1}^{-1}).                  \tag{1}
 \end{aligned}
$$
The scalar $\delta_j$ is the single-ended change
of Isometry (4) in this chirality. The norm is
the full odd array norm of Odd, so the first
bound includes the exceptional output. These
bounds will be used with the **same** odd
coefficient in a problem with several marks.

## 2. Calculation of the leading array

Work first on a protected short rectangle.
At fixed gauge arguments use the displaced
reference at the input and the zero-wave step.
The open word of $(T^0_j-S_j)X_{j+1}$ gives one
outgoing slot by Rectangular (7) with the
pre-projection argument of Birth §2. Strip the
common scalar and graph. Call this odd coefficient
$F(a,B)$ where $a$ is the fine slice variable and
$B$ the coarse potential. It is inserted in the
exponent with one odd variable on the left.
One may do this because the one open end and
the displacement have the indicated zero
anticommutators, with the full insertion even.
At the flat point $F_0=0$. Its stationary jets
through degree two vanish in the uncut cover
calculation by Isometry §2 and the product rule.
The errors from the cut have the bounds (2)
there. In particular this cancellation includes
the fine **second** stationary derivative.

For the fluctuation calculation at $B=0$, write
$F_i$ for the homogeneous order $i$ in $a$.
Let $W_1$ be the first homogeneous term of the
unmarked occupied exponent in Loop §2, using
the same displacement. For a centered Gaussian
$Z$ on the fine slice at unit inverse coupling,
put
$$
      D_j^{\rm odd}=\mathbb E F_2(Z,0)
                       +\mathbb E[F_1(Z,0) W_1(Z,0)] .            \tag{2}
$$
Use the original slot order with the external
odd variable stripped off on the left. This gives
one and three slots. In the covariance term the
two orders in half the square are identical
before stripping the source. The sign is plus.
The scalar part of $W_1$ is zero by color. The
possible pairing with the classical cubic vanishes
at $B=0$ by the integration by parts of Mixed
§1, since its contracted gradient is a color
covector invariant on each slice link. This
argument is on the entire covector before applying
the colored response. The same observation kills
a mean first derivative due to a quadratic
change of slice. Linear changes identify the
conditional Gaussian on the two slices by
root fixing. Thus the formula is independent
of the stationary tree choice. At nonzero $B$
the remaining terms to joint order two are the
stationary jets just considered, by Mixed (3)–(5).

At fixed $L$, (2) has uniform exponential sums
on the cover, including a fixed number of slot
moments. The derivatives of the added loops are
finite at that ratio, and the cell normalization
uses a fixed group of children. In the contraction
of the two first derivatives sum first from the
one marked root over its factor, then over the
exponentially local joining covariance, then
over the other rooted kernel at the hit as in
Loop §2. The same argument for the two arguments
of $F_2$ uses just one rooted sum and the bounded
covariance. Thus this bound has **no scale
polynomial**. It is essential that the Gaussian
calculation be made at the conditional step
before passing to any massless pole.

## 3. Remainder in the marked norm

Let $\widehat D_j^{\rm odd}$ denote a regular
representation of (2) on the level-$j$ lattice
as in Match §1. Transport each slot from the
marked root, insert the actual spin lifts, cut
at $\delta_L b$ and use a common good rectangle.
Its value at the identity is the signed
periodization up to the exponentially small
cut error. Projection on evaluation does not
alter the projected flat tensor. No correction of
the one-slot reading is made. In the norm of Odd,
$\|\widehat D_j^{\rm odd}\|\le C_{L,h}$ by the
exponential sums of §2. With $y=x_{j+1}$,
$g=y^{-1/2}$ and $b=b(x_j)$ we have
$$
 \left\|U_j-\beta_{j+1}^{-1}\widehat D_j^{\rm odd}\right\|
       \le p_j (g^3+y^{-11/8}).                                    \tag{3}
$$

Use the actual representation of Match §3 as in
Thread §4, with $\widehat W_{j+1}$ and the incoming
remainder of Running (4). All unmarked parameters,
thresholds and repairs are held fixed. The single
marked occurrence is estimated by the rooted sums
of Local §2. The following details specify the
orders retained in this application.

1. The new path difference is zero on a failed
   common cell test and has the regular extension
   and derivatives of Isometry §2. Its whole read
   is included in the guarded rectangle. Keep
   the old tests in every difference used to form
   a common lift. Incidence to any flag, long
   attachment, omitted comparison tail or change
   of test has the bounds of Match §2 and Odd §1.
   They cost at most $p_j g^3$, since $b$ grows
   as $\log^2 x_j$ and the side grows exponentially.
   For the extra profiles through second order
   use the common marginal on the joint read sets.
   Removing an interior profile costs
   $p_jg^{-C}\exp[-c_L S_y^2/(1+b)^C]$. The
   linear conditional mean in the uncut calculation
   is the same at all stationary tags by §2.
   Subtract it in the covariance over tags as in
   Mixed §3. Only overlapping windows need this
   subtraction and their polynomial count is
   included. This gives (2) with the actual
   support convention, up to the displayed errors.
2. Through six normalized output derivatives the
   Taylor remainder after degree two is $p_jg^3$.
   Use the unscaled differentiated estimates through
   order eight for the marked open end, including
   the matrix square root, just as in Thread §4.
   Three or more differentiated weak arguments
   bring their own three small factors. For fewer
   use Taylor's formula on the common chart. For
   terms of higher total order in a connected sum
   assign orders as in Match §2. On the disk
   of radius $c g^{-1}(1+b+S_y)^{-M}$, with $c$
   small and $M$ large at fixed $L,h$, a single
   distinguished hit may cost $p_j$. Other vertices
   are summed using their small rescaled hits.
   Undoing three powers gives the same error.
   This includes the corrections producing higher
   odd degrees. Exceptional output is estimated on
   its actual forced lists by item 1.
3. The zeroth fine response is zero at flat links
   for **every** wave, since $T_j^0-S_j$ vanishes
   there. The common multiplier $e^{z_j/2}$ and
   the wave change of the transfer have cost
   $O_{L,h}(g^2)$ by Residue (1). Their contribution
   with the varying insertion costs $p_j g^3$.
   In the terms linear in the order-two comparison
   $\widehat W_{j+1}$ one can use the flat insertion
   and flat kernels up to this same cost. They
   contribute zero, including contractions into
   the raw measured letter, since its entire
   coefficient then vanishes. The arbitrary
   order-two scalar correction has the same bound
   against the varying insertion without any Taylor
   expansion of the scalar. The unmarked remainder
   multiplied by a distinguished hit costs
   $p_j y^{-11/8}$ by Running (4). No differentiability
   in ordinary unit directions is needed of that
   remainder.
4. The other terms through order two are exactly
   the stationary and fluctuation terms of §2.
   Restoring transports on (2) and varying its
   flat reference cost $p_jg^3$ after its
   $\beta_{j+1}^{-1}$ multiplier. A restoration
   of equal kinetic copies cancels on the common
   chart. A difference again has the flagged
   estimate of item 1.

This proves (3) and the first line of (1).

## 4. Reading the coefficient

Use a formal one-covariance calculation on a finite
signed auxiliary torus, as in Mesh §3, this time
with one occurrence of $F$ and one raw **output**
letter. Its odd logarithmic derivative has zero
constant and zero Gaussian first mean. Thus in
the order-two term of the normalized two-source
reading it acts simply by (2) on the flat reference.
A variation of the output vacuum denominator
multiplies a zero zeroth numerator. At fixed gauge
arguments compute instead by Chain (4). Moving
the output letter to the input on the left, the
minus of Residue (3) places the varied raw letter
first since the two raw $X$'s anticommute. Removing
the right-hand charge gives exactly
$$
                   [(T^0_j-S_j) K S_j^T]_2
$$
averaged with the conditional covariance. The
first scalar derivative of the empty expectation
vanishes by color and the zeroth numerator still
vanishes. This argument takes place at a flat
germ with nonzero free coefficient, before taking
the two limits. It includes the product
$F_1 W_1$ with its internal contractions. Dropping
those would generally change the answer.

The common period limit and then right amputation
therefore give $\delta_j$ on taking $\varphi$,
by Isometry (4). For the physical mesh the error
of using that limit on $\widehat D_j^{\rm odd}$
is at most $C_{L,h}(e^{-c_L b}+n_j^{-1})$.
Indeed the single remaining internal pair, if
present, has integrable symbol bounded by
$C_L(1+|k|^{-1})$ and derivative by
$C_L(1+|k|^{-2})$ away from zero. For its mesh
sum at displacement $d$ the cells within
$8\pi/n_j$ of zero cost $C_L n_j^{-3}$, and
the other cells cost $C_L(1+|d|)/n_j$ in error
by the derivative estimate. The only exterior
pair is regular after right amputation, with
error $C_L(1+|d'|)/n_j$ by the free slope and
its regular end at displacement $d'$. There
is no double exterior pole. The exponential
moments of (2) pay both costs including the
periodization signs. This also justifies the
order of limits by taking the auxiliary side
large first and then the exterior mode soft.
Apply Residue (4) to (3). This gives the second
line of (1) since $p_j y^{-11/8}=o(1/y)$.
The estimate is for one label before pairing
with any other physical insertion.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
