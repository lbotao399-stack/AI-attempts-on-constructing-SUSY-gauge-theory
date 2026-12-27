# Point values from finitely many separated Euclidean tests with an error bound

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D05 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.


* [Two distances §§1–4, (1)–(10)](overlap_sector_wick_dec26.md)
  **ed1e798e85039aa4c4c5c7c817cae317abfabea9**.
* [Four signs §§1 and 4, (2)](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [States §§1–3, (1)–(2)](overlap_antiperiodic_states_dec25.md)
  **29703740ecaae04097e2ee4d223ae7b8436f0ae7**.
* [Joint §§3–4, (6)](overlap_joint_covariance_joint_dec27.md)
  **9fa47ef5e44830ca1cd6a6b248637c0a923896e0**.
* [Data §§3–4, (5)](overlap_joint_covariance_data_dec27.md)
  **efae74d7d14096fb82149bdeb433fd558727ba3b**.

## 1. The estimate needed before reconstruction

Two distances §3 uses a forward cone to
remove the smearing in a Wick comparison.
Here one can use just four coordinate
reflections. This gives a common error
estimate also for the comparison of
**Euclidean** functionals without a
spectrum hypothesis. It works on large
continuum cubes with periodic even fields.

Write $\mathsf W(x,y)$ for the matrix
of connected pair distributions of
Two distances §1 in the six even fields.
In the lemma allow any finite list with
the following properties on the regions used.

* The means and pairings are distributions
  on smooth tests, including joint tests.
  The means are constant and the pairings
  invariant under simultaneous translations.
* In each coordinate there is an antilinear
  reflection $\Theta_i$ through the coordinate
  plane at zero, reversing that coordinate
  and acting on the field labels by a fixed
  invertible involution with conjugation.
  For positive-side single-field tests the form
  $[f,g]_i=\mathsf W(\Theta_i f,g)$ is positive
  semidefinite. Here $f,g$ include their labels,
  and the expression means the bilinear pairing
  with the indicated two test vectors.

For the connected form this last condition
follows from reflection positivity including
the constant by subtracting the means when
the reflection is the adjoint. Only local
translations of pairs inside the chart
are used. A reflected pair of translated
profiles must remain in that chart. A
continuum torus with a chart containing
the closed unit ball suffices.

Take the unit vector $u=(1,1,1,1)/2$.
In the two open balls of radius $1/32$
about $-u/2,u/2$ respectively, **the
distribution has a smooth density**.
For tests cut off in smaller balls, one
fixed finite list of smooth separated
measurements bounds all the derivatives
on a neighborhood of the central pair.
The list includes joint profiles, which
need not be tensor products. Truncation
of an ordinary Fourier series gives an
estimate of the value there with a tail
controlled by those same numbers.

## 2. Differentiation without a spectral assumption

Fix an axis $i$ and let $T_t$ translate a
positive profile a distance $t$ along it.
Use $\delta=1/32$ when the profiles are
in the positive ball or the image of
the negative ball under the reflection.
For $|t|\le\delta$ they have positive
margin. Write $\|f\|_i^2=[f,f]_i$.
For sufficiently small real increments
about any such translation,
$$
       [T_s f,T_t g]_i
         =[T_{(s+t)/2} f,T_{(s+t)/2} g]_i .                        \tag{1}
$$
Indeed the difference of the two shifts
is removed by translating the two physical
positions together, since the first shift
has sign reversed after reflection.
The smearing makes (1) smooth without
any density assertion. With
$F(t)=\|T_t f\|_i^2$, differentiating
$j$ times in each argument gives
$$
     F^{(2j)}(t)=2^{2j}\|T_t\partial_i^j f\|_i^2\ge0,\qquad
     \|\partial_i^j f\|_i
       \le \frac{\sqrt{(2j)!}}{(2\delta)^j}
       \left(\frac{F(\delta)+F(-\delta)}{2}\right)^{1/2}.            \tag{2}
$$
The profile derivatives in the two entries
each get the same sign. For the bound,
average Taylor's formula through degree
$2j+1$ at the two endpoints. Both integral
remainders have nonnegative sign since
$F^{(2j+2)}\ge0$. Retain term $2j$ in
the resulting sum of nonnegative terms.
The other factor of a pairing is bounded
using the same inequality with $j=0$.
Cauchy–Schwarz holds also for this
possibly degenerate form, by positivity
of the sum with every complex multiplier.

## 3. A single smooth test for the derivative costs

Choose real smooth cutoffs in the two
balls, equal to one on any prescribed
smaller closed concentric balls. Use the
open unit cube centered at zero for each
position. For Fourier modes $m,n\in\mathbb Z^4$
let $M$ be the largest absolute component of
the two modes. Pair the kernel against the
cutoffs times $\exp(-2\pi\mathrm i m\cdot x)$
and $\exp(-2\pi\mathrm i n\cdot y)$.
Here the dot uses the coordinate duality.
These pairings are the eight-dimensional
Fourier coefficients of the localized
distribution on a unit torus, with no
change to the physical boundary conditions.

For $p\ge1$ let $A_p$ be the larger of
one and both cutoff norms in $C^{2p}$.
For $M\ge2$ take $p=p(M)$ the largest integer
between one and $\lfloor\log M\rfloor$ with
$$
   2^p(1+(2\delta)^{-1})^p(2p)!\,A_p^2\le M^{p/4}.                  \tag{3}
$$
If none qualifies, or $M<2$, take $p=0$.
Every fixed positive integer qualifies
eventually, hence $p(M)\to\infty$.

For every mode pair take the axis $i$
containing its largest component, resolving
ties in a fixed order. Take every pair of
field labels. Represent the two cutoff
modes as $\Theta_i f$ and $g$ respectively.
For each of the two sides also allow up to
$p$ derivatives in that axis **on the cutoff
alone**, before representing that side.
Call each resulting individual positive
profile $b$. Define the nonnegative number
$$
 \mathcal T=
  \sum_{\substack{m,n\in\mathbb Z^4\\\mathrm{Fourier\ modes}}}
   \max(1,M)^{-p(M)/2}
   \sum_{\substack{b\\\mathrm{listed\ profiles}}}
         \frac{\|T_\delta b\|_i^2+\|T_{-\delta} b\|_i^2}{2}.         \tag{4}
$$
Repeated profiles in this list cause no
difficulty. This is one linear combination
of a finite number of **joint** test
readings of the connected matrix. Indeed
write out the two test factors of each
summand, including conjugation, and sum
them first as tensor products for each
ordered pair of labels. For fixed derivative
order $l$ and $p\ge l$, each such product
has $C^l$ norm at most
$C_l(1+M)^{2l}A_p^2$. Shifts and the finitely
many reflection matrices cost fixed constants.
By (3) and $p(M)\to\infty$, the weighted
series converges absolutely in every $C^l$,
including the mode count bounded by
$C(1+M)^7$ at given $M$ and the profile
count bounded by $C(1+p)$ per mode pair.
The supports are in a fixed compact set.
Each pair has a gap in its indicated axis
of at least $2(1/4-1/32-\delta)$. Thus
(4) involves only separated tests. To pass
from full to connected readings use also
the finitely many constant means, each
tested on one profile of integral one.

## 4. Recovering the values

For $p\ge1$ apply $\partial_i^p$ to the
exponential on the side with largest
frequency. The resulting multiple has
modulus $(2\pi M)^p$. To express the
product with the cutoff $\chi$, for that
exponential $v$ use
$$
 \chi\partial_i^p v
   =\sum_{\substack{0\le j\le p\\\mathrm{Leibniz\ terms}}}
       (-1)^{p-j}\binom pj
       \partial_i^j\big((\partial_i^{p-j}\chi)v\big).               \tag{5}
$$
Expanding the right side cancels all
terms with derivatives left on $\chi$.
After reflection the outer derivative
can acquire a sign, which has modulus one.
Use (2) on this side and on the other
side with order zero. By (4) each
endpoint root mean square is bounded by
$M^{p/4}\sqrt{\mathcal T}$. Thus for every
matrix entry the Fourier coefficient
has absolute value bounded by
$$
   (2\pi M)^{-p}2^p(1+(2\delta)^{-1})^p(2p)!\,
                      M^{p/2}\mathcal T
       \le M^{-p/4}\mathcal T.                                     \tag{6}
$$
For $p=0$ the bound is $\mathcal T$.
Consequently these are rapidly decreasing
coefficients. Their absolutely convergent
Fourier series, also after every fixed
differentiation, represents the original
localized distribution by uniqueness.
Vary the smaller balls to obtain §1.

In particular the error in each central
entry on retaining modes $M\le J$ is at
most
$$
 \mathcal T
 \sum_{\substack{M>J\\\mathrm{frequency\ shells}}}
       \big((2M+1)^8-(2M-1)^8\big)M^{-p(M)/4}.                      \tag{7}
$$
Take $J\ge1$. The multiplier of
$\mathcal T$ tends to zero and depends
only on the fixed cutoffs and $\delta$.
For a numerical upper bound once any
integer $p_0>32$ qualifies in (3) at
$J+1$ and is below the logarithmic cap,
use $p(M)\ge p_0$ thereafter and the
convergent power sum. The proof gives a
uniform modulus for the central value in
terms of finitely many separated data
at any specified accuracy.

In particular distributional convergence
on these separated tests between such
functionals implies convergence of the
central values. First (4) stays bounded,
then use (7) uniformly and pass to the
limit on the retained modes. This use
does not assume any positive-energy
representation, differentiability of the
unlocalized distribution, or positivity
on a finite lattice. For the adjoint
hierarchy, Four signs and States specify
the reflections on the six labels, and
Joint (6) and Data give the corresponding
four-space conditions. Their application
to the rescaled fields requires keeping
the same reflection matrices at all
scales.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
