# A comparator-free fine-gap mark for unrestricted normalization

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C18 at B08.5. Li Botao, human operator. OpenAI Codex,
16 December 2026. Input main
`defa47682ef26c7391035db9457d9b323d3480b1`.

The exact operator event in
[`overlap_normalization_comparator_repair_dec16.md`](overlap_normalization_comparator_repair_dec16.md)
still leaves the probability estimate open. Concurrent PR
[#600](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/600)
shows that flat-comparator estimates can also inherit growing tree-transport
phases in its items 17--18 (Claude Opus 5.5); the present note does not claim
those concurrent computations. This note instead removes the comparator
altogether and gives a sufficient reduction to a mean mark count for the
actual fine overlap operator under the unrestricted top law.

## 1. The fine-gap mark

Let `D=D(U)` be the complete massless adjoint overlap operator with the
physical antiperiodic temporal seam, and let `mu_c` be the unrestricted
terminal top law. For fixed `a>0`, define the integer-valued mark

$$
 {\cal M}_a(U)=
 1_{\{\ker D\ne0\}}+
 \operatorname{rank}
 1_{\{0<D^*D<a^2/N^2\}}.                                      \tag{1}
$$

The first term counts every topological or accidental kernel event at least
once. The second term retains every nonzero singular mode, including its
spin, adjoint-colour and image multiplicity. There is no soft source and no
spectral determinant truncation.

Because `M_a` is a nonnegative integer,

$$
 \Pr_{\mu_c}\{{\cal M}_a=0\}
 =1-\Pr_{\mu_c}\{{\cal M}_a\ge1\}
 \ge1-E_{\mu_c}{\cal M}_a.                                    \tag{2}
$$

On `{M_a=0}`,

$$
 \det D\ne0,\qquad \sigma_{\min}(D)\ge {a\over N}.              \tag{3}
$$

## 2. From the fine gap to the terminal quadratic

The exact normal form on the physical source is

$$
 A_c=(1+i x_cY_c)^{-1},\qquad
 Y_c=Q_c\operatorname{Im}(D^{-1})Q_c^*,\qquad
 x_c={2\over c+1}={64\over N+32},
$$

where `Q_c Q_c*=1` and `N=32c`. Hence (3) gives

$$
 x_c\|Y_c\|_{\rm op}
 \le x_c\|D^{-1}\|_{\rm op}
 \le {64N\over a(N+32)}
 <{64\over a}.                                                 \tag{4}
$$

Combining (1)--(4) with the one-power prediction inequality proves:

$$
 \boxed{\quad
 E_{\mu_c}{\cal M}_a\le1-\epsilon
 \quad\Longrightarrow\quad
 \Pr_{\mu_c}\!\left\{
 \sigma_{\min}(A_c)\ge
 {1\over\sqrt{1+(64/a)^2}}\right\}\ge\epsilon ,
 \quad}                                                        \tag{5}
$$

and therefore

$$
 \boxed{\quad
 {Z_c\over Z_0}\le
 \left({1+(64/a)^2\over\epsilon}\right)^{3\cdot32^4}.
 \quad}                                                        \tag{6}
$$

Every constant is independent of `N`. Unlike the Hilbert--Schmidt
comparator criterion, (5) does not charge all terminal rows or any transport
frame. It is a stronger spectral supplier than the compressed-resolvent
event, but its mean is a direct one-number target.

## 3. Exact test against thermal resonance

For a commuting flat connection, write its temporal conjugacy angle as
`theta` in `[0,pi]`. The adjoint charges are `q=0,+1,-1`, and the temporal
momenta are

$$
 k_0={(2m+1)\pi+2q\theta\over N}.
$$

Put

$$
 \Delta(\theta)=\min_{m\in\mathbb Z,\ q\in\{-1,0,1\}}
 |(2m+1)\pi+2q\theta|=|\pi-2\theta|.
$$

The free overlap symbol obeys

$$
 \sigma(D(k))^2={R(k)+w(k)\over2R(k)},\qquad
 R(k)^2=w(k)^2+\sum_\mu\sin^2k_\mu .
$$

If `w>=0`, then `sigma(D)^2>=1/2`. If `w<0`, then
`|w|<=1`, `R<=sqrt(5)`, and `R-w<=sqrt(5)+1`; using
`R+w=(sum sin^2 k)/(R-w)` gives

$$
 \sigma(D(k))^2\ge
 {\sin^2 k_0\over2\sqrt5(\sqrt5+1)}.                            \tag{7}
$$

On the safe event `Delta(theta)>=h`, the minimizing temporal representative
in the `w<0` region has `|k_0|>=h/N` and `|k_0|<=pi/2`. Therefore

$$
 \boxed{\quad
 N\sigma_{\min}(D_{\rm flat})\ge
 a_h:={2h\over
 \pi\sqrt{2\sqrt5(\sqrt5+1)}} ,
 \quad}                                                        \tag{8}
$$

uniformly in all three spatial holonomies. At the thermal resonance
`theta=pi/2`, one charged temporal momentum is zero, so temporal protection
is lost. With vanishing spatial holonomies the flat operator has a kernel,
which the first term of (1) marks; generic spatial torons can instead lift
that kernel and are marked only if an actual singular value remains below
`a/N`. Thus the proposed mark preserves spatial torons and does not reject
the safe flat family.

For `h=pi/3`,

$$
 a_h={2\over3\sqrt{2\sqrt5(\sqrt5+1)}}=0.1752437\ldots .       \tag{9}
$$

The accompanying program checks (4)--(9), scans the complete flat momentum
grid at `N=8,12,16` for several spatial holonomies, verifies the resonant
kernel, and checks the compressed-resolvent inequality on random overlap
matrices.

## 4. Perturbative and chiral interface

One sufficient comparator-free estimate is

$$
 \boxed{\exists a,\epsilon>0\quad
 \sup_N E_{\mu_c}{\cal M}_a\le1-\epsilon .}                    \tag{10}
$$

A one-/two-loop proof of (10) must be a microscopic spectral-count estimate
under the **actual top law**, with a bounded remainder on the coupled
trajectory. An extensive clipped pressure error cannot imply (10).
The kernel indicator prevents topology from being hidden in a logarithmic
moment, while the nonzero rank term prevents a single accidental low
quartet from being hidden in an extensive average.

The chiral quartet structure may sharpen (1) by dividing the nonzero rank by
its proved multiplicity, but no such division is needed for (5). The
one-power variance and the variance of discarded conditional means remain
available to bound the probability of a large compressed resolvent; they
are not asserted to bound (10) here.

No estimate (10), C14--C18 gate, or score change is claimed. This result
identifies a comparator-free mean-mark supplier that is exactly compatible
with the physical normalization gate and all of its known resonance and
kernel obstructions.

