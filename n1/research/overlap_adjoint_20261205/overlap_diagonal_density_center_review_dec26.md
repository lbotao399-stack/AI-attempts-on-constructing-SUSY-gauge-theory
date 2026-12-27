# Scientific review of the global commutant of completed slab insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed Local.

**ACCEPT [Center (1)–(4)](overlap_diagonal_density_center_dec26.md)**
at **affe0b5d61507114c7eec2b98d59a63fd796f69a**
conditional on [Slab (1)–(5)](overlap_diagonal_density_slab_dec26.md)
**3baf44b89977cfbce4ebb808ea7e96fdb85e9341**
and the other cited inputs. All eight match disk and
**29296e82f444c554b4e056470b35b2d0852e6627**.
The five earlier inputs outside this series match main
**29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22) on p. 1038. Transfer retains the
ordered product and shared draws. The donor separates
source sites. The adjoint estimates supply the internal
coincidences. Keep the selected zero-energy-density
limit of the massless adjoint Majorana overlap with
periodic SU(2) links, spin antiperiodic on every axis,
trivial center background and all saturations in one
vacuum normalization. Keep the cutoff limit at fixed
period before the selected period limit.

## 1. Fixed width

Use the cell of Slab §3. In [Local §§2–3](overlap_diagonal_density_local_dec26.md)
**35515869cc1bde938293cc00fcd9a11ad9090df2**
the tensor approximation now uses Slab (2) on the
joint test including the fixed exterior. During
the telescoping replacement of disconnected groups
all preceding choices enter that exterior term by
term. Every estimate uses one insertion of the
whole test between the original planes. At each step
choose the next tolerance using the finite sum
of absolute coefficients already fixed.

On connected tuples retain the entire tuned
coefficient of [Norm (7)](overlap_diagonal_density_norm_dec26.md)
**9aa07406d81c0526053dc4e3a9777ad3fe560c8b**
in Slab (5). The number of centers costs $C M^4$
with the scale ratio $M=a_0/a_q$. Undoing the
leading coefficient at the full assigned top
$w_{\mathbf n}$ and using its tuning top
$\varpi_{\mathbf n}$ gives
$$
 M^4 M^{w_{\mathbf n}-4}M^{-\varpi_{\mathbf n}-1/2}
                  \le M^{-1/2}.
$$
The shorter terms or separated singleton
replacements are then handled at fixed $q$.
There is no dependence on the incoming Hilbert
vector. This gives norm approximation for (1)
at the stipulated cell width.

## 2. Diagonal operators commute with every slab

Use [Sectors (1a) and Theorem 2](overlap_schedule_sectors_dec26.md)
**6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
Its diagonal algebra $\mathcal Z$ commutes with
the translation group. For $Z\in\mathcal Z$,
both $Z$ and $Z^*$ preserve every domain of the
energy $H$. In particular they preserve
$\mathcal D_\infty=\bigcap_{k\ge1}D(H^k)$.
By [Operators (1)–(5)](overlap_schedule_operators_dec26.md)
**5fdc4007b02847b5bae766d53876d553a19fee4e**
the sharp-time form $\varphi_V(g)$ on a spatial
test $g$ is continuous in a fixed energy graph
norm on both entries. Smearing the real time near
zero and taking the limit in Theorem 2(b) of
Sectors gives, for $\psi',\psi\in\mathcal D_\infty$,
$$
 \varphi_V(g)(Z^*\psi',\psi)=
           \varphi_V(g)(\psi',Z\psi).
$$
There is no assertion that the form acts as
an operator at sharp time. The positive heat
intervals in (1a) put both vectors in these
domains. The norm estimate in Operators (1)
permits integration with the given margins.
This proves commutation for single insertions
by Local density. Scalar terms insert heat.

For strict time order use [Positive energy §4](overlap_full_action_cone_dec26.md)
**bcb145815c642316efb7af87b585df84a3adaf51**.
Composition translates later intervals by
the sum of earlier widths on the common core.
Only the ordering permutation contributes a
graded sign. For separated supports whose
time projections overlap, Operators Lemma 2(c)
applies on a compact set of distinct points
also after adjoining the shifted separated
input. The discarded weight is in $[0,1]$
and supported within $2/l$ of a time equality.
Its integral against the bounded vector times
the fixed profiles tends to zero. A mean
term retains its integration variable.
Reflection about the slab midpoint and reversal
give the identical support estimate for the
adjoint by [Translations (9)–(10)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
and Positive energy §4.

Thus for the slab $A$, its strict-time sums
$A_l$ and separated inputs $F,G$,
$$
\begin{aligned}
 \langle[G],ZA[F]\rangle
 &=\lim_l\langle[G],ZA_l[F]\rangle\\
 &=\lim_l\langle A_l^*[G],Z[F]\rangle\\
 &=\langle A^*[G],Z[F]\rangle .
\end{aligned}
$$
This avoids requiring $Z[F]$ to be separated
or controlling the time partitions in derivative
norms. Use density, then Slab (2) on the joint
test partitioned into separated boxes. Section 1
applies to all completed tests in a sufficiently
large cell of width $\ell=3^i/2$. For a compact
test $E$ in a narrower slab of width $\tau$,
$$
  (Z\mathbf O(E,\tau)-\mathbf O(E,\tau)Z)
        e^{-(\ell-\tau)H}=0.
$$
The right heat factor is self-adjoint with
zero kernel by spectral calculus. Its range
is dense. Boundedness gives Center (2).

## 3. Global commutant

Let $\mathcal B$ be the von Neumann algebra
of the bounded slabs. For $X\in\mathcal B'$
the empty insertions include all positive
heat times, so $X,X^*$ commute with the
spectral projections of $H$ and preserve
$\mathcal D_\infty$. Near each $0<t<\tau$
fix $0<u<\min(t,\tau-t,1)$ and use
$$
 e^{-tH}\varphi_V(g)e^{-(\tau-t)H}
 =
 e^{-(t-u)H}\big(e^{-uH}\varphi_V(g)e^{-uH}\big)
                  e^{-(\tau-t-u)H}.
$$
Operators (1) bounds the middle factor.
Both outer heat factors are norm continuous
there, so vanishing of all compact smooth
time smearings of the commutator gives
pointwise vanishing. At $t=\tau/2$ let
$\tau\downarrow0$ in pairings on
$\mathcal D_\infty$. Both heat factors in
the original form tend strongly to the identity
in every fixed graph norm there. Operators (3)
gives
$$
 \varphi_V(g)(X^*\psi',\psi)=
                \varphi_V(g)(\psi',X\psi).
$$
Real-time translation followed by Operators
(4)–(5) gives operator commutation first on
tensor profiles and then on all compact smooth
profiles. Domain invariance permits products.
In particular for $A\in\mathcal P_{\rm loc}$
and $\psi',\psi\in\mathcal P_{\rm loc}\Omega$,
$$
 \langle\psi',XA\psi\rangle
       =\langle A^*\psi',X\psi\rangle .
$$
This is precisely Sectors Theorem 2(c).
Together with §2, the bicommutant theorem
and abelianness give
$$
 \mathcal B'=\mathcal Z,\qquad
 \mathcal B=\mathcal Z',\qquad
 \mathcal B\cap\mathcal B'=\mathcal Z .
$$
[Covariance (5)](overlap_full_action_covariance_dec26.md)
**1557853631869268666bd7bf68d3ff42cfce6106**
reduces null labels with their actual contacts
and inverts the finite triangular change on
representatives. No block crosses either gap.
A scalar contributes the heat insertion, so
the two presentations generate the same
global algebra. The proof gives no local net
identification, electric generator construction,
uniform estimate for thin slabs, uniqueness of
the sector or spectral gap.

## 4. Checks

I checked Git objects and ancestry, read the
proofs and reran these finite tests.

* [Operators](check_overlap_schedule_operators_dec26.py)
  **563fae4be01888b2a5a51127b91016e2680bbc0e**
  passed 34,029 comparisons.
* [Sectors](check_overlap_schedule_sectors_dec26.py)
  **f06ea42618697fac8291fa069a40c91dc3b54a48**
  passed 2,954 comparisons.
* [Full action](check_overlap_full_action_dec26.py)
  **f5cb0ce1b19e16584200b835afeeafb0175ecb51**
  passed 16 tests.

My independent interval test checked 83,728
selections on 10,700 tuples for the discard
support and its reflected reversal. In 320
rational matrix cases with nonsymmetric $X$
commuting with heat, dropping the adjoint on
$X$ changed all 320 results and leaving the
two heat intervals unswapped under the adjoint
changed 240. A separate one-sided convergence
control checked 3,240 finite inputs. A
truncated weighted coordinate sum on finite
sequences stabilizes on the graph of the full
sum. Projection away from the graph's scalar
coordinate commutes with every truncation
acting into the sequence space, yet fails to
commute with the bounded extension reading
the scalar coordinate. These checks concern
finite identities. The two
limits in Center (3) and the graph norm limit
use the analytic arguments above.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 26 December 2026 UTC.
