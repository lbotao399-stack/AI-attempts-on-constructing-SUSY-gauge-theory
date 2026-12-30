# Localization of the original six energy rows

Use [Thermal](thermal.md) and the notation of November
§§10.2–4. Here $U$ is the fine input, $V$ is the output,
and all tags and true fields are shared. The block ratio
is $L$, the range parameter is $r$, the fine coupling is
$\beta$, $t$ is its weak threshold and $t'\asymp t$ is
the output threshold. The notation $r_p$ is reserved for
a plaquette chord and $n_b$ for a noise chord.
The constants $C_L,c_L$ can depend on the fixed step data.
The [uniform requirements](iteration.md) include them.

Choose one real Lipschitz function on the physical box,
equal to one on the requested anchors, between zero and
one everywhere, zero outside a fixed enlargement. At the
step under consideration let $D$ be its length unit in
**coarse sites**. Its Lipschitz constant is at most $C/D$
in those coordinates. Denote the sampled weights on the
physical fine, noise and coarse anchors by $w$. Use a
row's actual oriented position, including the fine
subcell location if used. Shifting by a bounded number of
sites in **an estimate** costs $O_L(1/D)$ in the weight.
No discontinuous selector is shifted.

Write $M_0$ for an upper bound on the number of fine,
coarse and noise rows in the box and its $O_L(r)$
buffers. One may use $C_L(1+D)^4$ when $r=o(D)$.
Use the cut rows of (10.9), with superscript $R$
on the clipped action for that path truncation.
On kept rows the difference from the full action,
or from another such cut at the next step, is bounded
by $C_L t^2 e^{-c_L r}$ per anchor. This uses the
actual selector $m_p$, the exponential tail of the
coefficients with spare rate beyond $1/r_{\rm sel}$
and Cauchy–Schwarz for the difference of squares.
The direct term is unchanged.

## 1. A weighted exact identity with a small error

Let $q_f(w)$ and $q_c(w)$ denote the fine and coarse
sums of (27) with their respective weights and the step
truncations. Let $q_n(w)=\sum_b w_b\kappa n_b^2/2$.
Let $E_\alpha$ be the six signed families of (10.9),
including channel weights. Set
$\varepsilon=C_L(1+r)/D$. Then

$$
 \begin{aligned}
 q_f(w)+q_n(w)-q_c(w)&=\sum_\alpha w_\alpha E_\alpha+e,\\
 |e|&\le\varepsilon
      \left[M_0 t^2+
        \sum_{r_p>t} t r_p+\sum_{n_b>2W_0t} n_b^2\right].
 \end{aligned}\tag{29}
$$

The last two sums need only inputs in the numerical
buffer of the weighted rows. Thus every large input in
the estimate is a real listed seed **provided** the
profiles are kept there. This provision is part of
[the component construction](component.md).

For the proof let $u=(e_f,Y)$ be the two fine row
components before clamping or masking together with
the noise vector. Let $v^0$ be the clamped and selected
output in (10.7), $T$ the actual truncated map from
$v^0$ to $(v,z)$ and $N$ the complementary map. Let
$W_i,W_o,W_n$ be the diagonal weights at their input,
output and complementary row locations respectively,
where $i$ includes noise. Put

$$
 B_T=W_i T-T W_o,\qquad B_N=W_n N-N W_o .
$$

Real inner products include all channel conventions,
or the argument can first be made channel by channel.
Expanding $\sum wE-(q_f+q_n-q_c)$ gives exactly

$$
 -\langle u,B_T v^0\rangle+
 \tfrac12\langle Tv^0,B_T v^0\rangle+
 \tfrac12\langle Nv^0,B_N v^0\rangle.                      \tag{30}
$$

Indeed the two occurrences of the unclipped output
cancel at the same location. The $-\|v^0\|^2/2$ part
cancels against the identity in the defect. The terms
containing $T^*T$ and $N^*N$ keep the weight on the
output endpoint. This computation uses real transpose
at the true transported entries. It needs no isometry
at those nonlinear fields.

Every nonzero commutator entry has the original path
coefficient times a weight difference of at most
$C_L(1+r)/D$. By (10.8), $|v^0|_\infty\le C_L t$,
so $B_Tv^0,B_Nv^0$ are bounded by $\varepsilon t$
after absorbing absolute row sums. They vanish outside
the buffers. The last two terms in (30) cost
$C_L\varepsilon M_0t^2$. For $u$, sum the absolute
truncated fine columns first. Weak sources cost at most
$C_L M_0 t$. Strong sources cost at most
$C_L\sum_{r_p>t}r_p$. Likewise the noise costs at most
$C_L M_0 t+C_L\sum_{n_b>2W_0t}n_b$. Multiplying by
$\varepsilon t$ gives (29) with an adjusted constant.
The argument applies to an actual registered patch.
Only entries in the finite paths meeting a nonzero
weight are used. Assigning zero to the weight outside
does not require an estimate on distant unobserved
fields.

## 2. Lower bound on the rows that remain

Let $\gamma=\lambda/\beta\le15/16$ with $\lambda\ge0$.
Here $\lambda$ is the *fixed* coefficient in the inserted
exponential. Set $d_\alpha=1-\gamma w_\alpha$.
For a selected affine row let
$P_\alpha(a)=|(La+f)_\alpha|^2/2$, with $L$ in this
formula denoting the affine matrix of (10.15),
including the channel square roots. Use zero on the
other rows. Below, an entire required product includes
all its original energy regions and their annuli.

On the required products joined to the observation,
together with its retained rows outside those products,
we have

$$
 \begin{aligned}
 \sum_\alpha d_\alpha(E_\alpha-P_\alpha(a))
   &\ge c_L t^2 m
     +c_L\sum_{r_p>t} t r_p+c_L\sum_{n_b>2W_0t}n_b^2\\
   &\quad-C_L M_0\big((1+r)^2t^3+t e^{-c_L r}\big).
 \end{aligned}\tag{31}
$$

Here $m$ counts **all** typed seeds of these products.
The strong and large-noise sums can be restricted to the
ones needed in (29). The sum on the left includes all
the energy rows of each joined required product, even
where the weight is zero. The last cost is for additional
ordinary rows in the retained box. We detail why (31)
uses only the original positive reserves.

**Inside the energy regions.** There are no affine
subtractions here by §10.3. Repeat the proof of
Lemma 10.3. The factors on positive terms are at least
$1/16$ and those on losses at most one. Read the
following estimates before summing the channels.

* At a listed weak fine seed the positive direct
  contribution is at least $c_J t^2$. At a strong
  plaquette it is at least $3b_f t r_p/4$. The
  possible negative part of failed secondary rows,
  including their large inputs, costs at most
  $C_J L^{-2}\sum_{r_p>t}t r_p$ by the witness and
  column counts. A noise seed contributes at least
  $c_J n_b^2$ once $W_0$ is large enough. These lower
  bounds precede multiplication by the positive weights.
* (10.12) keeps its positive second-range price up
  to $1/16$, with the same bounded flag reuse. Its
  first-range negative part is $O_L(t^4)$ per anchor.
  The third range and the affected mismatch and defect
  terms have the absolute loss in (10.14). That proof
  bounds sums of absolute contributions on the negative
  side, so the extra weights at most one preserve this
  upper bound. The complementary square is nonnegative.
* With $L$ sufficiently large for the fixed fraction
  $1/16$, then $W_0$ sufficiently large, the first
  two losses in (10.14) and the failed secondary
  terms use less than half the weighted strong and
  large-noise gains. For inputs above $t_{\rm large}$
  use $r^4 t/t_{\rm large}\to0$ for the remaining
  $C_L r^4 t^2$ loss per such input. It also covers
  the bounded number of corresponding third-range
  flag charges. Keep fixed positive fractions for the
  count and for the weighted sums as in
  [Strong §2](strong.md).
* The remaining errors from unaffected anchors and
  first-range coarse rows are $o_L(t^2)$ per seed by
  the same $r^6t_{\rm large}^2/t$, $r^4e^{-c_Lr}$
  and $r^4t^2$ bounds of Lemma 10.3. Decrease the
  remaining count rate once.

These comparisons specify sufficient slack on the actual
ratios and thresholds. They do not require a lower bound
on the ratio of two different component sizes.

**Outside the energy regions.** The proof of Corollary
10.4 gives the negative-part estimate per ordinary anchor
$C_L((1+r)^2t^3+t e^{-c_L r})$ even with the weights.
For a selected affine subtraction it uses the actual
difference $O_L(t^2)$ of two vectors of size $O_L(t)$.
For the coarse, mismatch and defect terms it uses the
individual lower estimates on the seed-free numerical
patch. No cancellation between differently weighted
rows is required. In the original annuli the total is
$o_L(t^2)$ per seed. Outside those annuli the new
intact anchors number at most $M_0$ up to the fixed
step constant. Their protected stencils have the same
bounds. This gives (31). When a differentiated profile
is present use its original supported range of fine
or noise chords and the same list of required answers.

Since $\varepsilon\to0$ relative to the retained constants,
the last two costs of (29) are absorbed in (31), with a
further fixed seed margin. The remaining error is small
even when $M_0 t^2$ itself is unbounded. The affine squares
that were subtracted are treated [next](squares.md).
