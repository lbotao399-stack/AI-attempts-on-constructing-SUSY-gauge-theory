# Uniform compensated marks on the complete flat-holonomy family

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 19 December
2026, continuing merged PRs #658 and #659.

**Status.** This note extends the free logarithmic benchmark of #659 from the
identity to every commuting flat `SU(2)` holonomy, including the exact
antiperiodic charged resonance.  It is a deterministic flat-family result,
not an interacting neighborhood estimate or a terminal normalization
theorem.

## 1. All three adjoint weights

Take the commuting constant links

\[
 U_\mu=\exp(i\theta_\mu\sigma_3/N),
\]

so the fundamental Polyakov eigenvalues are `exp(+/- i theta_mu)`. In a
common Cartan frame the neutral adjoint weight has momentum
shift

\[
 \alpha_0=(0,0,0,1/2),
\]

and the two charged weights have

\[
 \alpha_\pm=(\pm\theta_1/\pi,\pm\theta_2/\pi,
             \pm\theta_3/\pi,1/2\pm\theta_4/\pi).       \tag{1}
\]

Integer shifts are immaterial. For `c` equal to `0,+,-`, put

\[
 p_c(n)={2\pi\over N}(n+\alpha_c),
\]

where `n+alpha_c` is always taken in its centered representative modulo `N`.
Insert this momentum in the exact functions `a,b,R,v,r_N` of #659, and set

\[
 \boxed{\qquad
 Q_N(\theta)=3\sum_{c\in\{0,+,-\}}\sum_n
       {r_N(p_c(n))^2\over1+3r_N(p_c(n))}.\qquad}       \tag{2}
\]

The factor three in (2) is the single-quartet compensated mark. The three
adjoint weights replace the color factor three at the identity, so (2)
reduces exactly to #659 equation (6) when all angles vanish.

The angles are an auxiliary exact background diagnostic. They neither
replace the physical gauge law nor soften, average or alter any terminal
source.

## 2. Uniform logarithmic bound and coefficient

For every shift `alpha` and every integer shell,

\[
 \#\{n: j\le|n+\alpha|<j+1\}\le C(1+j)^3,             \tag{3}
\]

with one constant independent of `alpha`: cover each shifted lattice point
by its unit cube and enlarge the Euclidean annulus by two.  The symbol bounds
(8)--(10) of #659 depend only on the momentum representative and remain
unchanged.  Applying (3) separately to the three weights gives

\[
 \sup_\theta Q_N(\theta)\le C(1+\log N).               \tag{4}
\]

The small-momentum expansion is uniform in the shift.  For a fixed shift,
the difference between the shifted and unshifted four-dimensional sums of
`(1+4 pi^2 |n+alpha|^2)^(-2)` has a finite limit after subtracting their
common logarithm.  This follows by pairing unit cubes and applying the
gradient bound `C(1+|x|)^(-5)` away from the finitely many cubes meeting the
origin. Therefore every flat holonomy has

\[
 \boxed{\qquad
 Q_N(\theta)={9\over8\pi^2}\log N+O_\theta(1),
 \qquad}                                                \tag{5}
\]

and the upper `O(log N)` estimate is uniform in all angles. The leading
coefficient is independent of the toron.

## 3. Exact thermal resonance

Set the spatial angles to zero and `theta_4=pi/2`. Then
`alpha_+` has temporal component one and `alpha_-` has temporal component
zero. Each charged weight contains one zero four-momentum. At those two
quartets,

\[
 v=0,\qquad r_N=1,\qquad {3r_N^2\over1+3r_N}={3\over4}. \tag{6}
\]

Thus the exact charged resonance contributes `3/2` to (2), but (4) remains
valid. The massless Pfaffian vanishes on this flat field. Consequently the
field is null for the unsaturated vacuum density but can contribute to a
kernel-saturating physical source polynomial. Equation (6) shows that the
compensated statistic itself charges rather than hides the resonance; it
does not bound the saturated coefficient.

The free benchmark required by the interacting remainder proposed in #659
equation (16) is compatible with the full flat toron family. Equation (16)
itself is neither tested nor proved here. Neighborhoods of resonant fields,
accidental kernels,
noncommuting curvature, charged saturation, terminal images, collar and
separated/charged tests, and exceptional source integrability remain open.
No sector, source, image or research route is pooled. No C14--C18 gate,
continuum theorem, ledger edit or score is claimed. PRs #600 and #603 are
untouched.

Unlike #659, this note includes every commuting flat toron and the exact
charged thermal resonance; unlike #658, it proves no interacting action-shell
or neighborhood estimate; unlike #600, it uses no Wegner hypothesis or local
spectral averaging.

## 4. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_compensated_flat_dec19.py
```

The checker evaluates (2) on exact resonant, central and deterministic random
flat holonomies, verifies the charged zero-mode contribution, explicitly
checks shifted shell counts, and samples the uniform mark bound numerically.
It does not integrate the physical gauge law.
