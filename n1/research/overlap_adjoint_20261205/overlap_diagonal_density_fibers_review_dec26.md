# Scientific review of completed products on the original vacuum sectors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. My earlier reviews
include Slab, Positive energy and Spacetime.

**ACCEPT [Fibers (1)–(6)](overlap_diagonal_density_fibers_dec26.md)**
at **8b774d4f37e5013115ad45d2af33023fc6f9d25b**
under the stated assumptions. The nine inputs
match disk and **845deef8bb5fffe7e0233b1cdb77e825af0b2483**.
The six earlier inputs also match main
**29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The donor
separates source sites. Internal coincidences use
the adjoint inputs. Retain the massless adjoint
Majorana overlap, periodic SU(2) links, all four
spin axes antiperiodic, trivial center background
and all saturations with one vacuum denominator.
Take the cutoff limit at fixed period before the
selected period limit with zero energy density.

## 1. One exceptional set

By [Center (2), (4)](overlap_diagonal_density_center_dec26.md)
**affe0b5d61507114c7eec2b98d59a63fd796f69a**
the completed operators commute with all indicators
of the original decomposition in
[Sectors (4), (12)](overlap_schedule_sectors_dec26.md)
**6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
Localizing the norm bound to an arbitrary measurable
set proves the pointwise bound for each rational
complex combination of fundamental sections.
Taking their countable intersection gives both
well-definedness on a dense span and the norm bound
for the unique bounded extension. Simple multiples
of these sections recover the global operator.

Apply this argument also to every rational complex
combination of the countable operator data of §1.
Evaluation in each surviving fiber is contractive
on that span. It extends to its operator norm closure,
so a relation with zero global difference still has
zero difference there. [Slab (2)](overlap_diagonal_density_slab_dec26.md)
**3baf44b89977cfbce4ebb808ea7e96fdb85e9341**
places every compact test at a rational width in this
closure. On intersecting boxes convergence can be
tested in a single larger compact set.

For a real width $s$ keep one rational $\tau$ strictly
between the support and all nearby widths. The
semigroup law at rational widths proves independence
of $\tau$. For $s,s'>\tau$ the spectral theorem gives
$$
 \left\|e^{-(s-\tau)H_\lambda}-e^{-(s'-\tau)H_\lambda}\right\|
 \le \frac{|s-s'|}{\mathrm e\,(\min(s,s')-\tau)} .
$$
The same bound holds globally. The heat is on the
right, so the support stays fixed. Thus the extension
by widths preserves (2) with the actual global norm.
For (3), variations of translated or reflected
tests converge in all fixed seminorms inside the
margins. Spatial conjugation needs only strong
continuity at the last step. This avoids any norm
continuity assumption at zero heat time.

## 2. Reflection space

Empty intervals on either side of the insertion
act trivially next to the unit vacuum. They give
independence of the interval in (4). At a common
width $\tau$ the shifted reflected list obeys
$T_{\tau e_4}\Theta E=\Theta T_{-\tau e_4}E$.
Hence by [Positive energy §4](overlap_full_action_cone_dec26.md)
**bcb145815c642316efb7af87b585df84a3adaf51**
and Fibers (3),
$$
 \begin{aligned}
 \omega_\lambda((\Theta E)F)
 &=\langle\Omega_\lambda,\mathbf O_\lambda(E,\tau)^*
                  \mathbf O_\lambda(F,\tau)\Omega_\lambda\rangle\\
 &=\langle[E]_\lambda,[F]_\lambda\rangle .
 \end{aligned}
$$
The adjoint already includes the reversal. No
additional permutation is needed. This argument
keeps all terms within a list, including the scalar
prescription of [Translations (5), (9)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**.

The countable separated vectors from Slab §1 are
globally total. Orthogonalizing their sections
and putting zero on measurable zero residual sets
gives a measurable projection onto their fiberwise
closed span. It fixes every generating section.
Its direct integral is the identity, so the projection
is the identity almost everywhere. Repeat for a
countable base of boxes. For a fixed energy graph
norm in the full half-space, approximate the input
in norm at fixed $t>0$ and apply $e^{-tH_\lambda}$.
The translated classes are still separated and
$(1+H_\lambda)^k e^{-tH_\lambda}$ is bounded for
every fixed $k\ge0$. Then decrease $t$ to zero
in graph norm on the target domain, as in
[Local §4](overlap_diagonal_density_local_dec26.md)
**35515869cc1bde938293cc00fcd9a11ad9090df2**.

## 3. Projection and comparison

With independent positive shifts understood,
[Spacetime (4)–(5)](overlap_full_action_spacetime_dec26.md)
**96ff6408c49d9aea6939e35f77c443f345327355**
gives, for every positive test class $[W]$,
$$
 \langle[W],\mathsf E_0([uE]-[E])\rangle
 =L(\Theta W,uE)-L(\Theta W,E)=0 .
$$
Density, the cone and the rank-one assertion of
Sectors Theorem 3(c) now yield
$$
 0=\|\mathsf E_0([uE]-[E])\|^2
   =\int_\Lambda
       |\omega_\lambda(uE)-\omega_\lambda(E)|^2\,d\mu(\lambda).
$$
Equality of the global means alone would allow
cancellation between sectors. A fixed compact set
has bounded rotation orbit in position space, so
a common positive shift and width suffice on each
compact range. Use countable dense data first.
The pullbacks, derivative restrictions and finite
changes in [Covariance (5)](overlap_full_action_covariance_dec26.md)
**1557853631869268666bd7bf68d3ff42cfce6106**
are continuous on these tests. This gives (6) on
one set of full measure, with the stated mixing
in the original presentation.

For the centered singleton use uniqueness of the
bounded decomposition of Sectors (1a) on countable
data and the margins above. Consecutive intervals
then give the previous sector values with the
prescribed graded sign. Off the diagonals, each
pair excludes one proper hyperplane of time
directions. Choose a direction outside this finite
union and keep the strict time order on a product
neighborhood. Equation (6), Sectors §4 and
[Operators (25)](overlap_schedule_operators_dec26.md)
**5fdc4007b02847b5bae766d53876d553a19fee4e**
give agreement on tensor tests there. Use a finite
cover and tensor approximation for compact joint
tests. A single centered null label has zero matrix
elements between separated classes and hence zero
bounded insertion. The subtraction is the global
one. A globally centered scalar may still have a
nonzero mean in an individual sector.

## 4. Checks and scope

I used **git hash-object**, **git rev-parse**, **sed**,
**rg** and **python3 -I -B -W error**. Checks for
[Sectors](check_overlap_schedule_sectors_dec26.py),
[Operators](check_overlap_schedule_operators_dec26.py)
and [Full action](check_overlap_full_action_dec26.py) passed.

In 16 exact weighted direct sums with fiber
dimensions 1, 2 and 4 I checked 128 indicator
bounds, 144 width extensions, 192 Gram tests
and 48 span tests. Extending the width on the
wrong side changed 93 results. In all 16 direct
sums a separate control had zero global mean and
strictly positive projected squared norm. In
264 distinct-point configurations I checked
6,864 pairs with a strict separating margin.

These finite checks do not establish the analytic
inputs. The result uses the chosen extension at
coincidences. It entails neither uniqueness of
such an extension nor a sharp-time coincident
product. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
