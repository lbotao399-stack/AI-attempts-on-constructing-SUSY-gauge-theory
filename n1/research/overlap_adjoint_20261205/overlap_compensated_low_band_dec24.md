# The compensated terminal low band and a fractional gap test

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Overlap-adjoint-20261205, C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 Pacific time.
Input main **16b2975e30af2807219161300996293a8822fbd7**.
Use [relative energy (3)–(5)](overlap_terminal_relative_energy_dec24.md)
and [the sorted low products](overlap_zero_transfer_weights_dec24.md).
The missing estimate is a cutoff-uniform gap probability in the physical top law.

## 1. Exact null contribution and fully damped endpoint

Keep $D$, $Q$, $t=2/(b-1)$, $r=\operatorname{rank}Q$, and the original
terminal probability $\mathbb P_t=p_c\,d\mu_\beta/Z_c$. Use the pure
energy deformation $D_\eta=D+\eta D^\dagger D$ in the compensated trial.
Let $d=\dim\ker D$ and $\Pi_0$ be identity on the fine kernel and zero elsewhere.
On positive top support $Q$ is injective on $\ker D$. Let $H=(Q\ker D)^\perp$
and let $Q_H$ read $Q$ in an orthonormal basis of $H$. The other rows supply
the exact null factor. A superscript $+$ is the inverse on nonzero eigenspaces
and zero on the kernel. A primed determinant multiplies nonzero eigenvalues,
with empty product one. The compensated weight is
$$
 \boxed{\displaystyle
 \widetilde p_\eta=
 \frac{|\det{}'D|^{1/2}t^{d/2}\det{}'(Q\Pi_0Q^\dagger)^{1/2}}
      {(1+t)^{r/2}}\,
       |\det_H(1+t Q_H D_\eta^+ Q_H^\dagger)|^{1/2}.}              \tag{1}
$$
In the determinant factorization for $D_\eta+e\,1$, the fine determinant
is $e^d(\det{}'D_\eta+o(1))$. The terminal determinant is that of
$$
 1+(t/e)Q\Pi_0 Q^\dagger+
       tQ(D_\eta+e\,1)^{-1}(1-\Pi_0)Q^\dagger.
$$
On $Q\ker D\oplus H$ the first block has leading determinant
$(t/e)^d\det{}'(Q\Pi_0 Q^\dagger)$ and inverse $O(e)$.
Both connecting blocks are bounded. The complementary Schur determinant
converges to the last determinant in (1), invertible by accretivity.
The compensator reduces $|\det{}'D_\eta|^{1/2}$ to $|\det{}'D|^{1/2}$
because $1+\eta D^\dagger$ is identity on the kernel.
If $Q$ misses a kernel direction, both top weights are zero.

The same block inversion gives the trial quadratic
$$
 \mathcal A_{t,\eta}=0\ \text{on }Q\ker D,\qquad
 \mathcal A_{t,\eta}|_H=(1+t)(1+tQ_H D_\eta^+ Q_H^\dagger)^{-1}.    \tag{2}
$$
The off-diagonal blocks converge to zero. On a fixed field $D_\eta^+$
tends to zero as $\eta\to\infty$. The prefactor in (1) is the fully
damped compensated weight. It equals $(1+t)^{-r/2}p_0$ on invertible
fields and retains the exact kernel volume on null strata.
The limit passes through the integral at each fixed cutoff. Indeed the
compensated determinant is that of $D+tQ^\dagger Q(1+\eta D^\dagger)^{-1}$
with the contact division. The added term has rank at most $r$ and norm
at most $t$. All but the first $r$ singular values are at most one by
interlacing, and the largest are at most $1+t$. Thus $\widetilde p_\eta\le1$.
This domination gives no cutoff-uniform ratio to $Z_0$.

## 2. A quadratic cost for the distant spectral band

Choose $\eta=1/t$. An eigenvalue $\lambda$ of $D$ with $x=|\lambda|>0$
becomes of modulus $x\sqrt{1+\eta(2+\eta)x^2}$, so its inverse has
modulus at most $1/x$ and at most $t/x^2$.
Write $K_>$ for the part of $Q_H D_\eta^+Q_H^\dagger$ from $x>w$,
and $K_{\le}$ for its part from nonzero $x\le w$. Both are accretive.
If $\Pi_>$ is identity on the spectral space $x>w$ and zero elsewhere,
$$
 t\|K_>\|\le(t/w)^2,\qquad
 t\|K_>\|_1\le(t/w)^2\operatorname{Tr}(Q_H\Pi_>Q_H^\dagger).
$$
Here $\|\cdot\|_1$ is trace norm and other matrix norms are operator norms.
The trace bound factors the normal fine inverse into its unitary phase
and two square roots of its absolute value, then uses the product of
the two Hilbert–Schmidt norms.

Replacing the complementary determinant in (1) by
$|\det_H(1+t K_{\le})|^{1/2}$ has absolute log cost at most
$$
 \boxed{\displaystyle
 \tfrac12(t/w)^2\operatorname{Tr}(Q_H\Pi_>Q_H^\dagger).}             \tag{3}
$$
Interpolate by $1+tK_{\le}+u tK_>$ for $0\le u\le1$.
Each inverse is a contraction and the absolute log derivative costs
at most $t\|K_>\|_1/2$. The null factor is untouched.
The two reads of (2) compare within a singular-value factor
$1+(t/w)^2$ by comparing both resolvent products. This extends over
their common zero space. At $w=t\beta^{3/100}$ the log cost is
at most $(r/2)\beta^{-3/50}$. The cost at $w=a/\sqrt{\ell}$ from
[zero transfer (3)–(6)](overlap_zero_transfer_series_dec24.md) still
grows as $\ell$ in this deterministic estimate when $t/a$ is fixed.
The two estimates have different windows.
This is a bound on deleting distant modes of the compensated trial.
Transfer to the physical weight and quadratic uses relative energy (3)–(4).

## 3. A fractional dyadic supplier in the physical law

At each $j=0,1,\ldots$ let $\Pi_j$ be the operator equal to identity
on the spectral interval $2^{-j-1}t<x\le2^{-j}t$ and zero elsewhere.
Put $V_j=\|Q\Pi_j Q^\dagger\|$. Identical eigenvalues are grouped,
and terminal images enter through the full original rows. Let $\mathcal I$
be the invertible stratum, and suppose $\mathbb P_t(\mathcal I)\ge p_0^{\rm gap}>0$.
For $0<q\le1$ suppose that for constants $A$ and $\alpha>q$,
$$
 \mathbb E_t[\mathbf1_{\mathcal I}V_j^q]\le A2^{-\alpha j}
 \quad\text{uniformly in }j\text{ and the fine cutoff}.             \tag{4}
$$
This is a target in the unrestricted physical probability.

On $\mathcal I$ put $X=t\|Q(D+t^{-1}D^\dagger D)^+Q^\dagger\|$.
The contribution from $x>t$ is at most one by the operator bound above.
In the $j$th shell the operator norm is at most $2^{j+1}V_j$
because the two restricted row maps have squared norm $V_j$.
With $S=1+2^q A/(1-2^{q-\alpha})$, subadditivity of the power $q$ gives
$$
 \mathbb E_t[\mathbf1_{\mathcal I}X^q]\le S .
$$
Put $M=(2S/p_0^{\rm gap})^{1/q}$. The physical top mass of
$\mathcal I\cap\{X\le M\}$ is at least $p_0^{\rm gap}/2$ by Markov.
Equation (2) gives a trial least singular value of at least
$(1+t)/(1+M)$ there. Relative energy (4) transfers this to the actual
quadratic, giving the implication
$$
 \boxed{\displaystyle
 \mathbb P_t\{\sigma_{\min}(\mathcal A_t)\ge(1+t)/(2(1+M))\}
                    \ge p_0^{\rm gap}/2.}                         \tag{5}
$$
The original vacuum product in [terminal gap (5)–(8)](overlap_terminal_gap_equivalence_dec23.md)
then gives the explicit original-vacuum bound
$$
 \frac{Z_c}{Z_0}\le \frac{2}{p_0^{\rm gap}}
                    \left(\frac{2(1+M)}{1+t}\right)^{r/2}
$$
at fixed $r$. Indeed the determinant of the physical quadratic has
absolute square root at least $[(1+t)/(2(1+M))]^{r/2}$ on the event in (5).

The bound (4) could come from the one-power prediction identity for
the bounded $V_j^{q/2}$ with the invertible-stratum indicator. This
requires conditional variance, variance of discarded means, coarse
predictor error and the predictor's own $L^2$ size. A two-loop safe arc can replace
$\mathcal I$ by a measurable event contained in $\mathcal I$ with
the same lower mass and the corresponding bounds in (4).
The [two-loop handoff](overlap_two_loop_normalization_handoff_dec23.md)
does not yet give these dyadic bounds. An error of order $\beta^{-3/50}$
independent of $j$ cannot be summed against $2^{jq}$.
The high-band estimate (3) therefore leaves the low cyclic remainder.

## 4. Resonance and one low quartet

In an algebraic resonance test double the real plane
$(s^2\,1+sJ)/(1+s^2)$ to make a quartet, where $J^2=-1$, $J^\dagger=-J$.
Take $Q=1$, and set $s=tu$, $0\le u\le1$, under reference density $du$,
$0<t\le1$. Then $x=tu/\sqrt{1+t^2u^2}$ and
$$
 p_c/t^2=\frac{u^2+(1+t)^{-2}}{1+t^2u^2}.
$$
This lies in $[1/8,2]$ and the normalized density in $[1/16,16]$.
Since $u/\sqrt2\le x/t\le u$, shell $j$ has probability at most
$16\sqrt2\,2^{-j}$ and $V_j=1$ there. Thus (4) holds for $\alpha=1$
and $0<q<1$. The expectation of $t/x$ diverges because the density
is bounded below at zero. The energy-deformed inverse also has
divergent first moment because its extra modulus multiplier is
at most two for $x\le t$.

Conversely take a quartet of singular value $x=t^2$ and an identity
quartet, with rows $Q=(\sqrt v\,1,\sqrt{1-v}\,1)$, $0<v\le1$.
Its total low visibility is only $v$, but the squared physical minimum is
$$
 \left[1+\left(\frac{t}{1+t}\right)^2 v^2(t^{-4}-1)\right]^{-1}
$$
by the massless Cayley identity. With $t$ exponentially small in $\beta$
and $v$ a negative power of $\beta$ this tends to zero. One-height
occupation cannot supply the decay in (4), and one quartet costs
only a logarithm in $1/t$ in clipped pressure. These are algebraic
fixtures, with no claim about their frequency under the gauge law.

Detected exact kernels retain the weight in (1) and have zero actual
gap. The invertible event in (4) is taken in the original top probability,
which still includes accidental and charged saturation. Both the
invertible mass bound and (4) remain open under the interacting law.
Coupled trajectory matching and C14.2/C18 completion remain open.

Replay from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_compensated_low_band_dec24.py
