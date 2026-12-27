# Scientific review of point recovery from separated Euclidean profiles

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D05 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Graph,
Births, Kinetic, Joint and Data on this branch.

**ACCEPT [Profiles (1)–(7)](overlap_joint_covariance_profiles_dec27.md)**
at **1982c3ad644e650e1b701e968ecf4503700de1a2**.
All five inputs match disk and
**27416b65f505ed3df34233a05f33255af81817e8**.
The three earlier ones match main
**b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

## 1. The local positive forms

Use the connected bilinear matrix $\mathsf W$ of
[Two distances §1](overlap_sector_wick_dec26.md)
**ed1e798e85039aa4c4c5c7c817cae317abfabea9**.
Subtracting the mean times the identity from
each field in the positive-side form gives the
connected form since the identity has expectation
one and the reflected mean is conjugated.
Each axis $i$ has its own positive semidefinite
form $[f,g]_i=\mathsf W(\Theta_i f,g)$, with
$\Theta_i$ the antilinear reflection. No common
generator or spectral measure is required.

The test translation $T_t$ of Profiles §2 moves
the support in the positive axial direction.
The reflected and ordinary positions in
$[T_s f,T_t g]_i$ have shifts $-s,t$. Adding
$(s-t)/2$ to both gives $-(s+t)/2,(s+t)/2$.
This proves (1) locally. For the centers in
Profiles §1 every coordinate has absolute value
$1/4$. The ball radius and each endpoint shift
$\delta$ are $1/32$. Hence each translated
support has axial margin at least $3/16$ and
lies inside the unit ball. The small variations
for differentiation still fit there.

The smeared pairing is smooth in the shifts
by smoothness of the test family in its fixed
support space. Each shift derivative gives
$-\partial_i$ on the original profile before
applying the reflection. At equal shifts the
mixed derivative of orders $j,j$ therefore
gives $(-1)^{2j}\|T_t\partial_i^j f\|_i^2$.
On the right of (1) it gives
$2^{-2j}F^{(2j)}(t)$ for $F(t)=\|T_t f\|_i^2$.
For each endpoint the Taylor remainder through
degree $2j+1$ is
$$
 \frac{\delta^{2j+2}}{(2j+1)!}
       \int_0^1(1-v)^{2j+1}F^{(2j+2)}(\pm v\delta)\,dv\ge0 .
$$
Averaging eliminates odd orders. Each even
term is nonnegative, yielding (2) with the
factor $(2\delta)^{-j}\sqrt{(2j)!}$, including
$j=0$. Complex positivity gives Cauchy–Schwarz
even on a null direction.

## 2. One joint test and its supports

For the mode pair $m,n$ and maximum component
magnitude $M$ of Profiles §3, use the designated
axis. Invertibility of the reflection permits
any desired first label and first cutoff mode.
For a norm summand with positive profile $b$
the joint test consists of the tensors
$\Theta_i T_{\pm\delta} b\otimes T_{\pm\delta} b$
with the two equal weights. The gap in coordinate
$i$ is at least $3/8$. Even the unions of the
two projected supports are separated. On the
left the number of positive coordinates is zero
or three, and on the right one or four. Every
coordinate still has magnitude at least $3/16$.
Thus any left and right points differ by at
least $3/8$ in some coordinate.

Write $p=p(M)$ and $A_p$ as in (3). For any
fixed derivative order $l$, eventually $p\ge l$
since each fixed positive integer qualifies
for all sufficiently large $M$. A derivative
through order $l$ on a profile can use up to
$p+l\le 2p$ derivatives on its cutoff. The
number of mode pairs in a shell is
$$
 (2M+1)^8-(2M-1)^8\le16(3M)^7\qquad(M\ge1).
$$
Counting both sides and cutoff orders uses at
most a fixed multiple of $1+p$. Thus the sum
of the weighted joint test norms on one large
shell is at most
$$
 C_l M^{7+2l}(1+p)M^{-p/2}A_p^2
          \le C'_l M^{8+2l-p/4}.
$$
This uses (3) and $p\le\log M$. Once $p\ge8l+44$
the exponent is at most $-3$. The finitely
many earlier shells, including $p=0$, are
smooth. Absolute convergence with fixed
compact support holds in every test seminorm.
Consequently $\mathcal T$ of (4) is a single
smooth matrix test, equivalently finitely many
scalar joint profiles. Pairing after summation
is justified by distributional continuity.
The mean correction uses finitely many
constant one-point readings.

## 3. Coefficients and tail

In (5) the coefficient of the term with $k$
derivatives on the exponential out of $p$ is
$$
 \sum_{\substack{k\le j\le p\\\mathrm{Leibniz\ terms}}}
 (-1)^{p-j}\binom pj\binom jk
       =\binom pk(1-1)^{p-k}.
$$
It vanishes for $k<p$ and equals one for $k=p$.
A derivative moved across the normal reflection
has a minus sign. Its modulus is one. By the
nonnegative summands of (4) each required
endpoint mean square is bounded by
$M^{p/2}\mathcal T$ for $p>0$. The two
square roots give this same factor once.
After applying (2), summing the binomial
coefficients and dividing by $(2\pi M)^p$,
(3) gives the bound
$$
 (2\pi M)^{-p}M^{p/4}M^{p/2}\mathcal T
       \le M^{-p/4}\mathcal T .
$$
At $p=0$ apply Cauchy–Schwarz directly with
the order-zero estimate. Every fixed derivative
of the localized Fourier series is therefore
absolutely summable. Fourier uniqueness gives
the smooth representative where the cutoffs
are one. The localization only uses a unit
cube as Fourier coordinates.

For the retained shell bound $J\ge1$, once
$p_0>32$ qualifies at $J+1$ within the cap,
it qualifies thereafter. The error (7) in
each central entry is bounded by
$$
 16\cdot 3^7\,\mathcal T
       \int_J^\infty v^{7-p_0/4}\,dv
    =16\cdot 3^7\,\mathcal T
        \frac{J^{8-p_0/4}}{p_0/4-8}.
$$
Consequently convergence on the separated
joint tests bounds $\mathcal T$ uniformly,
and convergence on each fixed finite set
of modes then gives convergence of the central
values. The smooth joint test in (4) matters.
Convergence on just a prescribed countable
list of tensor products would require a
further bound to use that test.

## 4. Physical scope and checks

For the stated massless adjoint Majorana
overlap, keep periodic SU(2) links, four
antiperiodic spin axes, trivial imposed
center, zero angle, all saturations and
one original vacuum. Use the stated
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
estimates, PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
and adjoint hypotheses for the hierarchy.
The cutoff limit at fixed period precedes
the selected period limit.

[Four signs §4](overlap_antiperiodic_hierarchy_dec25.md)
**d952bce1348f10fc89a440d6ccea41c82a26e0b8**
and [States §§1–3](overlap_antiperiodic_states_dec25.md)
**29703740ecaae04097e2ee4d223ae7b8436f0ae7**
give the four coordinate forms for the six
even fields. In the [bilinear basis (1)](overlap_running_witness_dec25.md)
**fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**
the spin action with reversal exchanges the
two mass directions, fixes the axial component
normal to the plane and negates the other three.
Thus the real two-block dilation of Two distances
§2 commutes with each reflection.
[Matching (2), (7)](overlap_current_comparison_matching_dec26.md)
**9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**,
[Joint (6)](overlap_joint_covariance_joint_dec27.md)
**9fa47ef5e44830ca1cd6a6b248637c0a923896e0**
and [Data §§3–4](overlap_joint_covariance_data_dec27.md)
**efae74d7d14096fb82149bdeb433fd558727ba3b**
supply the common physical setting. I do
not use the spectrum argument of Two distances
§3, positivity on a discrete cutoff or any
claim of a uniform modulus without the
measurement (4). No grade.

I checked Git objects, ancestry and source
text. The five tests of the following run
passed.

    python3.13 -I -B -W error check_overlap_sector_wick_dec26.py

Independent exact checks covered 24 bilinear
images, 124 block commutations, 4,225 shift
pairs, 768 mixed Taylor checks, 4,753 Leibniz
coefficients, 4,753 factorial bounds, 65,536
support comparisons, 10,000 shell counts,
4,165 smooth order bounds and 96 power tails.
These finite calculations supplement the
distributional proof.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026 UTC.
