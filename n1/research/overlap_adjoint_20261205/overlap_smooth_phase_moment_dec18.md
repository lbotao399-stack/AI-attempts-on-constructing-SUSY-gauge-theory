# A smooth fourth moment gives a threshold-free unrestricted vacancy criterion

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 18 December
2026, continuing PRs #634--#636.

**Status.** The positive quartic remainder isolated in #636 can be used
directly. The fourfold minimum-singular subspace of the physical adjoint
terminal quadratic converts one smooth Schatten moment of the relative
quadratic into a pointwise vacancy bound. No quartet degeneracy of the
relative unitary is assumed. A cutoff-uniform interacting bound on that
moment remains open. No C14--C18 gate, continuum limit, or score is claimed.

## 1. Complete same-strength matrices

Use the same active polynomial strength, actual terminal quadratic `A`,
physical safe-flat predictor `B`, translated origin, terminal frame and
thermal seam as #634--#636. Thus

\[
 U=2A-1,\qquad V=2B-1,\qquad W=V^*U
\tag{1}
\]

are unitary and

\[
 D=(A-B)^*(A-B)={1-\operatorname {Re}W\over2},
 \qquad 0\le D\le1.                                      \tag{2}
\]

Choose the allowed fixed extension of the corrected safe-flat predictor inside
the same `Delta(theta_0)>=h` flat class used in #613. This is a predictor-only
choice outside the safe chart; it does not alter the endpoint density. The
operator estimate in #613, with its amplitude squared to match the later
polynomial-strength convention, gives

\[
 \sqrt a\,x\|Y_{\rm flat}\|_{\rm op}\le {1\over4\sqrt l},
 \qquad
 \sigma_{\min}(B)\ge
 b:=\left(1+{1\over16l}\right)^{-1/2}.                    \tag{3}
\]

In particular `m(B)<=1/16`, recovering the aggregate bound used by #634,
while (3) retains the stronger per-quartet information.

The squared singular values of `A` occur once per exact physical adjoint
quartet in the vacancy product. In particular the right singular subspace of
`A` at `sigma_min(A)` has complex dimension at least four. This physical
fourfold statement is used only for `A`; the eigenvalues of `D` need not have
any degeneracy.

For every integer `r>=1` define the complete one-power moment

\[
 Q_r=E_a\operatorname {Tr}D^r.                            \tag{4}
\]

The trace is over the full terminal space. It retains charged copies, image
multiplicities, thermal resonance and positive-body exact or accidental
kernels.

## 2. Rank-four min--max lemma

Put `s=sigma_min(A)` and let `E` be any four-dimensional subspace of its
minimum right singular space. For every unit vector `e` in `E`,

\[
 \|(A-B)e\|\ge \|Be\|-\|Ae\|\ge (b-s)_+ .                \tag{5}
\]

The min--max principle therefore gives

\[
 \lambda_4^\downarrow(D)\ge(b-s)_+^2,
 \qquad
 \operatorname {Tr}D^r\ge4(b-s)_+^{2r}.                  \tag{6}
\]

Consequently, pointwise,

\[
 s\ge\left(b-\left({\operatorname {Tr}D^r\over4}
                   \right)^{1/(2r)}\right)_+.             \tag{7}
\]

If `v_1,...,v_l` are the squared singular values once per physical quartet,
then every `v_j>=s^2`. The exact zero-count probability on the sample obeys

\[
 \prod_{j=1}^l v_j\ge
 \left(b-\left({\operatorname {Tr}D^r\over4}
                   \right)^{1/(2r)}\right)_+^{2l}.         \tag{8}
\]

This argument does not project onto a retained terminal sector. The
four-dimensional space in (5) is used only in the min--max proof; all
terminal directions remain in (2), (4), and the endpoint density.

## 3. Threshold-free Jensen theorem

For `q>=0` the function

\[
 q\longmapsto
 \left(b-(q/4)^{1/(2r)}\right)_+^{2l}                     \tag{9}
\]

is convex. Indeed `(q/4)^(1/(2r))` is concave, its negative plus `b` is
convex, taking the positive part preserves convexity, and the power `2l` is
convex and increasing on the nonnegative axis. Taking the complete endpoint
expectation in (8) and applying Jensen gives

\[
 \boxed{\quad
 {Z_0\over Z_a}=E_a\prod_{j=1}^l v_j
 \ge
 \left(b-(Q_r/4)^{1/(2r)}\right)_+^{2l}.
 \quad}                                                    \tag{10}
\]

Thus the single uniform estimate

\[
 Q_r<4b^{2r}                                               \tag{11}
\]

with fixed slack proves a positive original-unit vacancy. For the smooth
quartic moment `r=2`, the exact threshold is

\[
 \boxed{\qquad
 Q_2=E_a\operatorname {Tr}[(A-B)^*(A-B)]^2
       <{4\over(1+1/(16l))^2}
       ={1024l^2\over(16l+1)^2}.
 \qquad}                                                   \tag{12}
\]

For `l=3*32^4=3145728`, the right side is
`3.9999998410542853359...`; the weaker aggregate bound of #634 alone would
give `225/64`. This improves the scalar branch-count threshold obtained by
ignoring the physical fourfold minimum-singular space. It does not assume
that `D` itself has quartet-degenerate eigenvalues.

The constant is algebraically sharp under only (3) and the fourfold minimum.
Take `A=0` on one quartet and `A=1` on the others. On that quartet take `B`
on the terminal circle with singular value `b`, and take `B=1` elsewhere.
Then `m(B)=1/(16l+1)<1/16`, the vacancy is zero, and

\[
 \operatorname {Tr}D^r=4b^{2r}.                           \tag{13}
\]

This is a sharpness fixture, not a claim that the unrestricted physical law
concentrates on that background.

## 4. Full-multiplicity branch companion

For fixed `0<t<b^2`, mark every eigenvalue of `D` above `t`:

\[
 N_t=\#\{j:\lambda_j(D)>t\}.                              \tag{14}
\]

All complex multiplicities are counted. Pointwise,

\[
 N_t\le t^{-r}\operatorname {Tr}D^r.                     \tag{15}
\]

On `N_t<=3`, the four-dimensional minimum-singular subspace of `A`
intersects the spectral subspace `1_[0,t](D)` nontrivially. Equation (5) on
an intersecting unit vector gives

\[
 \sigma_{\min}(A)\ge b-\sqrt t.                           \tag{16}
\]

Since `P_a{N_t>=4}<=E_aN_t/4`, one obtains the event version

\[
 {Z_0\over Z_a}\ge
 \left(1-{Q_r\over4t^r}\right)_+
 (b-\sqrt t)^{2l}.                                        \tag{17}
\]

There is also a product-improved companion. On
`Tr D^r<=4t^r`, Hoelder's inequality gives

\[
 \operatorname {Tr}D\le4l^{1-1/r}t,
 \qquad
 m(A)\le M_{r,t}:=\left({1\over4}
                   +l^{(1-1/r)/2}\sqrt t\right)^2.        \tag{18}
\]

With `d_t=(b-\sqrt t)^2`, the logarithmic product estimate of #634 yields

\[
 \boxed{\quad
 {Z_0\over Z_a}\ge
 \left(1-{Q_r\over4t^r}\right)_+
 d_t^{M_{r,t}/(1-d_t)}.
 \quad}                                                    \tag{19}
\]

For `r=2` the exponent in (19) grows only with `sqrt(l)` at fixed `t`, while
(10) has exponent `2l`. Both require exactly the same strict threshold in
(12) after optimizing over fixed `t<b^2`.

If any right-hand side in (10), (17), or (19) equals `K>0`, the exact
nonnegative degree-`l` strength polynomial gives `Z_a>=a^l Z_1`. With

\[
 \epsilon=a^lK,                                           \tag{20}
\]

the unrestricted strength-one endpoint law satisfies

\[
 P_1\{s_{\min}(A_1)\ge\sqrt{\epsilon/2}\}
 \ge{\epsilon\over2-\epsilon}.                            \tag{21}
\]

## 5. Smooth perturbative and chiral supplier

If `K=Arg(W)` is the measurable Hermitian phase used in #635, with value
`pi` at `-1`, then functional calculus gives

\[
 D=\sin^2(K/2),\qquad
 \operatorname {Tr}D^2\le {1\over16}\operatorname {Tr}K^4.
                                                                    \tag{22}
\]

Unlike the discontinuous mark, `D` is a global polynomial in the complete
terminal unitaries. If a regular physical path has
`A-B=t C_1+O(t^2)`, then

\[
 \operatorname {Tr}D^2
 =t^4\operatorname {Tr}(C_1^*C_1)^2+O(t^5).               \tag{23}
\]

Thus (12) exposes a genuine four-point supplier. The RG-improved one- or
two-loop anomalous scaling and the chiral selection identities may be used
before blocking to control the complete tangent `C_1`; bounded higher
remainders must then be proved globally. The first-variation cancellation of
the relative scalar character does not by itself set `C_1=0`.

At `W=-1`, one has `D=1` and `Tr D^2` equals the full resonant dimension.
Hence thermal branch resonance is charged rather than hidden. Positive-body
kernels, charged-sector saturation and every image copy remain in the same
trace. A complete estimate must also retain transported physical rows and
the variance of discarded conditional means. The extensive clipped pressure
error does not imply (12), and a persistent fixed-strength noncontact term
still needs at least `beta^(3/50)` cyclic growth to defeat a translated
`beta^(-3/50)` gain.

Common endpoint bodies of zero actual density have zero `E_a` weight.
Independent insertions that saturate such bodies are outside this endpoint-
body theorem. No topology components, charges, sources or terminal sectors
are pooled.

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_smooth_phase_moment_dec18.py
```

The checker verifies the full-multiplicity moment mark, rank-four min--max
bound on noncommuting terminal matrices, Jensen and event vacancy bounds,
the exact strengthened threshold and sharpness fixture, phase fourth-moment
inequality, `W=-1` resonance, and the nonnegative strength-polynomial event
transfer. These are finite algebraic checks, not an interacting gauge
quadrature.

## 7. Independent review

- Technical review: `/root/averaged_comparator_technical`, PASS after checking
  the rank-four min--max argument without relative-unitary degeneracy,
  convexity and Jensen direction, full-multiplicity mark and intersection
  constants, Hoelder/product bound, strength transfer and checker. The review
  identified and checked the stronger #613 operator margin after requiring
  the fixed extension to stay in the same `h`-safe flat class.
- Scope review: `/root/averaged_comparator_scope`, SCOPE PASS after checking
  the unrestricted same-strength physical law, full multiplicities, the
  proof-only use of the four-dimensional subspace, kernels, resonance,
  charged saturation, image copies, zero bodies, conditional perturbative
  claims, no pooling, and separation from active PRs #600 and #603.

