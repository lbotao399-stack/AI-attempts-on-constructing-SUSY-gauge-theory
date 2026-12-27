# Scientific review of the rotation-covariant product change

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08,
D12, E11, E12.2, E13.2, E14.2, E15.2, E16.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. My earlier reviews
include Selection, Fields, Contacts, Outer and Cone.

**ACCEPT [Covariance §§1–4](overlap_full_action_covariance_dec26.md)**
at **1557853631869268666bd7bf68d3ff42cfce6106** with
the stated hypotheses. I checked the nine inputs at
**b5d3a0569df8f52b8ace02a0ebadf491908ed85e** plus
[Angular](overlap_full_action_angular_dec26.md)
**c8fba3ce8c9d555f1e94685377ab3d878ab79918**.
All ten match disk and
**c72760bff634de901552738f77cff1aa42e2d0a6**.
The three schedule inputs also match main
**82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The distinct-site
separation in (126.22) leaves the internal coincidence
estimates dependent on the cited adjoint results.

## 1. Integration on the compact group

Use the selected massless adjoint theory with $e=0$
and one vacuum denominator. On the representatives
$U$ the action of [Symmetry §§7, 9](overlap_schedule_symmetry_dec26.md)
**3d37f7dc1b91786a7556e9a66f32785911267f97**
preserves the filtration. At the first remaining
length $n$, Angular (3) leaves one output on the
full diagonal. A path in $\operatorname{Spin}(4)$
acts on every test by inverse pullback. For
$X(t)=\dot u(t)u(t)^{-1}$ the infinitesimal action
is on the left, including the minus sign on the
orbital test derivative. Both groups retain their
mutual distance. The joint seminorms control the
derivative also on each corrected term of $T'$.

By [Outer (4) and §4](overlap_full_action_outer_dec26.md)
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**
the total angular flux vanishes and its part on
the separated exterior $W$ is the ordinary action.
Thus the derivative of the joint value is minus
the expectation of the single defect $B'_X$ against
the rotated exterior. The single output, including
an integrated number, can be pulled back by ordinary
separated covariance. This proves the sign in (3).
Integrals along two paths with the same endpoint
agree on every detecting test. The normal jet
tests and the unit exterior row of
[Contacts §2](overlap_full_action_contacts_dec26.md)
**8bfeb1bac0f827d795692e19a75b7237e6197959**
give equality as coefficients. The same finite
matrix gives continuity from the endpoint values.

For transformations $g,h$ the difference for $gh$
first compares $ghv$ to $hv$, then $hv$ to $v$.
The first output pulls back through $h$, so
$$
 \rho_{gh}=\rho_h\rho_g,\qquad
 J_{gh}(v)=J_h(v)+h^{-1}J_g(hv).
$$
Normalized right Haar invariance gives
$$
 C_n=J_h+\rho_h C_n,\qquad J_h+\rho_h C_n-C_n=0 .
$$
This is the difference after **adding** the new
one-block correction. At length $n$ it has only
one output and all previous changes act trivially
on a singleton. Differentiating this zero difference
and detecting the resulting coefficient proves
vanishing in every exterior pairing of
[Ward §1](overlap_full_action_ward_dec26.md)
**607f2d52319db1f4cb2e03dc23d88e2f89852852**.
Only separated polynomial exteriors were rotated.

## 2. Symmetries, degree and inversion

For a signed proper spin lift $h$, the original
invariance and the earlier equivariant changes
give $J_h=0$. The Haar identity then fixes $C_n$
under $\rho_h$. For a coordinate reflection
$\theta$ conjugating the expectation puts the
reflected exterior first. Moving it back costs
$(-1)^{|v||W|}$ on both sides since the single
output has parity $|v|$. Thus
$$
 J_{\theta g\theta}(\theta v)=\theta J_g(v).
$$
The group automorphism preserves Haar measure,
and conjugation commutes with this real measure.
This proves the reflection rule, including order
reversal. Similarly the charge modulo four of
[Words (5)](overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1**
commutes with the ordinary rotations by Angular §1.
Acting simultaneously on the list and the separated
exterior in (3) gives the charge rule by detection.
In particular a numerical output is neutral. The
same comparison after permutation or raising the
input tops retains the shuffle signs and the
original lower-top coefficients.

The constant normal coefficients commute with
translation. For each first block $B$ let $l_B$
be the normal order spent there. On a later
merger with union $A$ the available top is
bounded by
$$
 4+\sum_{\substack{B\\\mathrm{first\ blocks}}}
        (w_B-l_B-4)
   = w_A-\sum_{\substack{B\\\mathrm{first\ blocks}}} l_B .
$$
[Orders (1)–(2)](overlap_full_action_orders_dec26.md)
**5abf7d1955d0baebcec3ca7903501f2fb9090f2a**
lifts both derivative lists to normal directions
of $A$ using the summed multiplicities. A scalar
integration terminates that block. Distinct
partitions give the ordinary two-stage composition
with signs from the original parities. Any term
other than the singleton partition strictly
decreases length. This proves triangular inversion
on decorated representative lists and stabilization
after finitely many steps on every fixed list.
A block crossing two separated groups has zero
restricted test with all derivatives. This gives
factorization without averaging two distant
groups over a single common rotation.

## 3. Original products and the Hilbert space

Apply Orders (4) first to the original centered
labels, expanding any one-point numbers linearly.
Only then apply $\widehat Z^{-1}$ to the resulting
representatives. This proves (5) without inverting
the null quotient or identifying an independent
polynomial column with a derivative in a product.
The finite changes on either side have support
inside the original projections. The stated
distributional change and rotation pairings extend
to Schwartz tests by rapid decay before each
numerical integration. Enclosing fluxes retain
their own support and separation requirements.

In a reflected pair the gap excludes every mixed
block. The reflection rule therefore identifies
the new form with the old form on the images under
$\widehat Z$. This descends to the null quotient.
Equation (5) supplies preimages of all original
positive-side classes. Even with unit initial
multiplicities the leading term on representatives
is the original product and every other product
has strictly smaller length. Induction including
the vacuum gives the same dense span. Completion
yields an onto isometry.

The map intertwines translations. The single
current in a disjoint shell is unchanged up to
a separated null, and no correction can join
it to an interior block. Hence the map intertwines
the enclosing operators on the core and their
closures in [Positive energy §§1–4](overlap_full_action_cone_dec26.md)
**bcb145815c642316efb7af87b585df84a3adaf51**.
The odd contact action still requires transport
of Ward (1).

## 4. Checks and scope

I used **git hash-object**, **git rev-parse**, **sed**,
**rg**, **python3 -I -B -W error** and
**python3.13 -I -B -W error**. Checks for
[Rotations](check_overlap_rotations_dec26.py),
[Symmetry](check_overlap_schedule_symmetry_dec26.py),
[Sectors](check_overlap_clustered_sectors_dec25.py)
and [Products](check_overlap_composite_products_dec25.py)
passed. In a quartic scalar example I checked the
256 fourth-moment entries of a spherical design,
576 signed-axis values and 432 cocycle and reflection
cases. Reversing composition changed 288 values
and reversing the correction sign changed 430.
I checked 3,937 reversal signs. Graded partition
models with numerical outputs and varying charge
and multiplicity passed 768 tests in each inverse
order. I checked 91,125 coefficients of nested
normal directions.

These tests are finite. The change is made after
the selected limits. The proof gives no ordinary
spin action on all original counterterms separately,
no rotation law on fixed-grid observations and no
spectral gap. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
