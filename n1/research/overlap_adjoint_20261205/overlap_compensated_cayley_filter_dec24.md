# A smooth compensated Cayley filter for the physical mark polynomial

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Overlap-adjoint-20261205, C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 Pacific time.
Input main **89c18ddf0263a58947c15cb660b36d81944c4e8b**.
Use the [centered physical polynomial](terminal_quadratic_response.md)
and [the compensated low band](overlap_compensated_low_band_dec24.md).

## 1. A circle operator after smooth filtering

Keep $D$, all transported rows $Q$, $t=2/(b-1)$ and centered
strength $\rho=t/(1+t)$. Keep the original gauge law and vacuum $p_0$
with integral $Z_0$. For $h>0$ put $f_h=(1+D^\dagger D/h^2)^{-1}$,
$J_h=f_h+(1-f_h)D$, and $\widehat D=D J_h^{-1}$.
Normality and $\operatorname{Re}D=D^\dagger D$ give a positive definite
real part for $J_h$. The factors commute and are normal.
The kernel is unchanged and $J_h=1$ on it.
Write $\Pi_0$ for identity on $\ker D$ and zero elsewhere.
A superscript $+$ is the inverse on the nonzero space and zero on the kernel.
For $S=D^+-(1-\Pi_0)$,
$$
 \widehat D^+-(1-\Pi_0)=f_h S.                                      \tag{1}
$$
Indeed $J_hD^+=(1-f_h)(1-\Pi_0)+f_hD^+$.
The right side of (1) is skew-Hermitian and changes sign under chirality.
Inverting on the nonzero space gives
$\operatorname{Re}\widehat D=\widehat D^\dagger\widehat D$.
The circle identity gives $D^\dagger=D(2D-1)^{-1}$, so the trial
is a real rational function of $D$. It retains the charge-transpose and
spin reality identities of [measure §§1–2](measure_and_chiral.md).
Interpolation from one to $f_h$ keeps the kernel and circle relation.
Each terminal lift retains its orientation on its nonzero support.

Divide the trial Pfaffian by $W_h=|\det J_h|^{-1/2}>0$.
The bare vacuum is restored since $\det\widehat D=\det D/\det J_h$,
including at zeros. The nonzero fine determinant changes by the same
factor on null fields since $J_h=1$ on the kernel.
Keep $W_h$ fixed at all strengths. The trial has the same quartet
factorization and forced kernel factor, with $f_hS$ in the regular block.
Its coefficients in the square of the common centered strength are nonnegative.

## 2. Response and determinant comparison

At nonzero singular value $x$ the absolute size of $S$ is $\sqrt{1-x^2}/x$.
Hence
$$
 \|(1-f_h)S\|\le\sup_{x\ge0}\frac{x}{h^2+x^2}=\frac1{2h},
 \qquad |f_h S|_{x>w}\le \frac{h^2}{w^3}.                         \tag{2}
$$
On positive top support let $H=(Q\ker D)^\perp$ and let $Q_H$ read on $H$.
At centered strength $s$ the physical read on $H$ is
$(1+sQ_H S Q_H^\dagger)^{-1}$ and the trial uses $f_h S$ instead.
Both inverses are contractions and both reads vanish on $Q\ker D$.
Their norm difference is at most $s/(2h)$ by the inverse identity.
The ratio of the reads on $H$ and its inverse each have norm at most
$1+s/(2h)$. The common exact kernel factor compares the undivided
weights by $(1+s/(2h))^{\pm r/2}$, with $r=\operatorname{rank}Q$.
Both weights vanish on an undetected kernel.

Dropping $x>w$ in the trial costs at most $s h^2/w^3$ in the read
and $(r/2)s h^2/w^3$ in absolute log weight by interpolation through
accretive inverses. The null factor is unchanged.
At $h=\rho\beta^{3/50}$ the physical read error is at most
$\tfrac12\beta^{-3/50}$. This deterministic rate also applies at the
bare couplings of [the tuned trajectory](overlap_occupied_trajectory_dec24.md).
The physical probability and cyclic growth still need a gauge estimate.

## 3. Triangular coefficient estimates in original vacuum units

Write $F_U(s)$ for the physical centered polynomial and $\widehat F_U(s)$
for the compensated trial. Let $w_k$ and $\widehat w_k$ be the integrals
of the coefficients of $z^k$ in $F_U(\rho\sqrt z)$ and
$\widehat F_U(\rho\sqrt z)$, both divided by $Z_0$.
Thus $w_0=\widehat w_0=1$. Put $m=r/4$ and $\varepsilon=\rho/(2h)$.
For $1\le k\le m$,
$$
 \boxed{\displaystyle
 \sqrt{w_k}\le \sqrt{\widehat w_k}
  +\sum_{i=0}^{k-1}\binom{m}{k-i}\varepsilon^{k-i}\sqrt{\widehat w_i},}
                                                                    \tag{3}
$$
and the reverse bound follows by interchanging the hats. In particular
$$
             |\sqrt{w_1}-\sqrt{\widehat w_1}|
                             \le\sqrt m\,\varepsilon .             \tag{4}
$$
At a detected field with $d$ exact zero modes the forced mark degree is
$b_0=d/4$. Let $a_i$ be the sorted singular values of the chiral off-diagonal
block of $\rho Q_H S Q_H^\dagger$, once per Kramers pair and padded with zeros
to $m-b_0$. Use hats for the trial. Weyl and (2) give
$|a_i-\widehat a_i|\le\varepsilon$. Both coefficients contain the same
factor from the fine nonzero determinant, kernel image and $\rho^{2b_0}$.
After factoring it out, the coefficients are elementary symmetric
functions of the squared amplitudes at degree $\ell=k-b_0$.
They vanish below $b_0$ and agree exactly at $b_0$.

For $\ell>0$ take the Euclidean norm over all $\ell$-subsets $I$ of
$\prod_{i\in I}a_i$. Bound each product by
$\prod_{i\in I}(\widehat a_i+\varepsilon)$ and expand.
At degree $j$, Cauchy–Schwarz over the $j$-subsets of $I$ costs
$\binom{\ell}{j}$ in the square, and each selected $j$-subset is counted
$\binom{m-b_0-j}{\ell-j}$ times. The square root of their product is
at most $\binom{m}{\ell-j}$. The $j=\ell$ term has factor one.
Apply the triangle inequality over $j$, restore the common square root,
and apply the $L^2(d\mu_\beta/Z_0)$ triangle inequality to prove (3).
For $k=1$ only $b_0=0$ can contribute a difference. The pointwise
difference of the two Euclidean norms is at most $\sqrt m\,\varepsilon$
times $\sqrt{p_0}$. The reverse $L^2(d\mu_\beta/Z_0)$ triangle proves (4).
Neither estimate assumes a uniform upper bound on the full top integral.

## 4. Labeled marks and one-power prediction

For disjoint chiral rank-two Kramers pairs, give each its own centered
strength $u_j$. The centered Pfaffian polynomial has degree at most one
per label, by skew rank two and the individual factors $(1-u_j)$.
To check the signs replace $D$ temporarily by $D_e=D+e\Pi_0$ with
$0<e\le1$. Then $D_e^{-1}-1=S+(e^{-1}-1)\Pi_0$ is accretive.
With $U$ equal to $u_j\,1$ on pair $j$, the squared polynomial is
$$
 \det D_e\,\det(1+U^{1/2}Q(D_e^{-1}-1)Q^\dagger U^{1/2}).
$$
The equality first holds for $0<u_j<1$ and continues as a polynomial,
using the determinant with $U$ on one side. At $u_j\ge0$ the second
determinant is nonzero by accretivity. The real polynomial has positive
sign by continuation from zero strength, where $D_e$ can be deformed to
identity within the strictly accretive real charge class. Set unused strengths to zero
and send the selected ones to infinity together to extract each
nonnegative labeled coefficient. Let $e\downarrow0$ in the undivided
polynomial. The same argument uses $\widehat D$ and the positive trial divisor.

For a fixed labeled subset set all other strengths to zero and restrict
$Q$ to the selected pairs. For $2k$ labels, its all-label coefficient
is exactly the degree-$k$ centered coefficient of that restriction.
The lower coefficients are sums over its labeled subfamilies,
retaining each multiplicity. Apply (3) with $m=k$. An odd all-label
coefficient vanishes by the same equal-strength quartet factorization.

At a common reduced strength use the count observable
$(r-\operatorname{Tr}\mathcal A^\dagger\mathcal A)/4$ from
[terminal prediction §4](overlap_terminal_prediction_dec16.md),
including all forced null marks. The pointwise difference from the trial
count is at most $rs/(4h)$ by (2) and contractivity.
The normalized density ratio between the laws is in
$[(1+s/(2h))^{-r},(1+s/(2h))^r]$.
Thus a strict trial count margin transfers if $s/h\to0$ at fixed $r$.
Keep the same filter and divisor at the two evaluations of
[the forward likelihood](overlap_two_list_forward_gate_dec22.md).
The one-power prediction identity retains the fine variance, variance
of discarded conditional means and coarse bias, and the predictor must
pay its own $L^2$ norm. A uniform trial count margin or two-list bound
under the actual gauge law is still missing.

At thermal resonance a mode at $x=c\rho$ is multiplied by
$(1+c^2\beta^{-3/25})^{-1}$ for the indicated $h$. It stays at its
original order. Detected accidental and charged nulls have the same
forced factor, while undetected kernels retain zero weight.
An extensive clipped-pressure estimate gives no bound on the unresolved
first filtered coefficient in (4). Unrestricted normalization and
the marked physical induction remain open.

Replay from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_compensated_cayley_filter_dec24.py
