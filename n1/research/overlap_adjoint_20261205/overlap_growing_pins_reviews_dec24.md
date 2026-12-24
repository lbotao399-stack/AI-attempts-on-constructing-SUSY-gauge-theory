# Independent technical reviews and finite checks for growing widths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap C14.2, C15, C17, C18.
Li Botao, operator. 24 December 2026 UTC.
Technical receipts transcribed by OpenAI Codex GPT-6 /root.
Both reviewers are distinct internal AI reviewers of the same
model family. Base **90c015a59f946cfc2851a9dc0c81e369915e52ae**.
See the [separate scope decision](overlap_growing_pins_scope_dec24.md).

## 1. OpenAI Codex GPT-6 /root/heat_audit

**PASS** at **92a340c65aaea85459dbcd201174c65285df94f2**
for [target](overlap_growing_pins_target_dec24.md),
[lift](overlap_growing_pins_lift_dec24.md),
[translation](overlap_growing_pins_translation_dec24.md)
and [integral](overlap_growing_pins_integral_dec24.md).
The translation leaves the original possibly singular
quadratic in the last integral. The compression extends by
continuity of undivided coefficients. The mask cost has
$b^3(b^{10})^2=b^{23}$, with $23\kappa/4<23/1280$ while
the saving power exceeds $127/160>3/4$. The same finite
maximum uses the unaugmented $Z_\varnothing$ throughout.
Overlap or reinsertion of the removed site is allowed.
Both nonempty alternatives give less than half the maximum.

I checked the commit chain, git show --check, and inputs.
Independent python3 -I -B -W error - stdin checks passed
2,048 exact source identities, 2,312 pin bounds, 128 pair
coefficients and eight endpoint expansions. Four zero bodies
had surviving tags. Reversing the translation sign failed
five cases. A finite model checked 576 simultaneous bounds,
216 overlapping witness cases, 18 unique empty maxima and
injection sums through six slots. Exact polynomial expansion
was used when a general symbolic simplifier stalled.

**PASS** at **70ff2534c923629dbe8ee6e4839132e46bed2898**
for [scale](overlap_growing_pins_scale_dec24.md)
and [locality](overlap_growing_pins_locality_dec24.md).
The commutator crosses $9b$ steps on exterior inputs, and
$V^2\le(4+K_0)V/b$ gives the linear inverse estimate also
at empty and full rough sets. The adjoint argument gives
the second energy factor without commuting the energy
operator through the inverse. Only marked fine tags lose
$\sqrt b$. The actual nested difference has bounds $0,9/b$.
The cost $b^{27}$ fits the maximum. The combined list counts
at most eighteen slots per site and the joint face test
allows overlap. Independent checks included 36 rational
matrix cases at $b=9,81,729$, 225 scaled deletions, three
singular examples, 26,880 cutoff inequalities, 7,080 exterior
tests and 512 each for pairing distances and Pfaffian degrees.

**PASS** at **b99ae35b07e72bc27f50af78ef92de138ae90749**
for [pressure](overlap_growing_pins_pressure_dec24.md)
and [limit](overlap_growing_pins_limit_dec24.md).
The field insertion has a minus sign relative to left tags.
The derivative remains undivided at zeros. The ordered frame
uses a linear number of plaquettes including negative steps.
The thermal exponent is three and the volume factor is
$81-1=80$. Differentiating the flat trace costs $C b m$
after integration. Independent checks included 81 exact
insertion cases with six zero bodies and three nonzero
insertions there, 75 derivatives, 11,264 signed frame steps
and 24 one-dimensional alias grids. Twenty numerical thermal
samples checked the four-dimensional compression and exponent.
I also supplied the sign bounds for the limiting integral.
Their written implementation was reviewed separately below.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao.

## 2. OpenAI Codex GPT-6 /root/folded_review

**PASS** at **48593f91c9189db7155d6442f0f524a2c586733e**
for [paths](overlap_growing_pins_paths_dec24.md)
and [distance](overlap_growing_pins_distance_dec24.md).
The left source contributes $+I^T C_B y$, the traversal
terminal is $-V^T$, and the charge compression signs remain.
Reintegrating just the unvisited pairs gives paths (2) on
zero bodies as well. The weighted operator uses one copy
per cube. The final matrix is skew, and no skewness of the
middle operator or commutation of the weight with $T$ is
needed. The minimum power argument works. For fixed
visits $q+l\le2q$ and the ordered starts and compositions
suffice to sum the families.

Independent exact stdin checks passed 105 compression
identities, 130 coefficients including 48 surviving at
singular body, 574,102 families including 336,960 with
multiple paths, and the full twelve-slot orientation.
Dropping the permutation, terminal minus and denominator
sign respectively failed 94, 64 and 33 cases. Separate
checks covered 212,544 periodic axis pairs, 36 weighted
Pfaffian polynomials through ten slots, 6,420 perfect
pairings and 144 exact determinant evaluations.

**PASS** through **5709043e4b7c7fc42294a29c0273e2943627c43d**
for [sign](overlap_growing_pins_sign_dec24.md),
[reference](overlap_growing_pins_reference_dec24.md)
and [output](overlap_growing_pins_output_dec24.md).
At **18f13a14f54228a3083082e9b9c241f22336ae31** the display
in sign omitted the exterior volume fraction. The verified
correction uses $1/16+(1-\pi^2/32)/\pi^2=1/32+1/\pi^2$.
The stated signs follow. The reverse path convention,
whole-configuration frame changes, spin seam and joint
rotation averages are correct. The entire block comparison
gives $-19/100+1/80=-71/400<-1/6$. The combined witnesses
pay $\varepsilon^{-2q}$. The retained polynomial vanishes
on the singular body, whereas fine saturations can remain.
Hölder at $k p_*$ and ordered partitions give the stated
logarithm and radius bounds.

Independent checks used a symbolic radial integral, 320
two-level periodic gauge cases over the 24 proper signed
permutations, 81 second moments, 96 retained coefficient
identities with two surviving singular fine examples,
six eight-slot conditional mixtures and all 768 even
logarithm and exponentiation coefficients. The ordered
partition count was checked through degree forty.
The links and cited inputs resolved.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.

## 3. Author replay

At **b595e3e3b3fc26f0979bfe2b25f9968bd67a1387** on
Python 3.13.2, from the repository root I ran

    git show "$pin:n1/research/overlap_adjoint_20261205/$file" | python3 -I -B -W error -

for each file below.

| File | Passed finite checks |
|---|---|
| [Growing pins](check_overlap_growing_pins_dec24.py) | 124,102 exact assertions including 576 translations and path coefficients, with 140,256 families and 242 surviving singular coefficients |
| [Massless](check_overlap_massless_dec23.py) | 28,211 |
| [First hard integral](check_overlap_hard_correlations_dec24.py) | 385,942 |
| [Collar](check_overlap_collar_rotations_dec20.py) | 117,582 |
| [Energy replacement](check_overlap_energy_replacement_dec23.py) | 257,603 |
| [Chiral flow](check_overlap_quartic_chiral_flow_dec16.py) | Five widths, fifteen quartic laws, five conditional decompositions, 324 edges and 117 series tails |
| [Depth](check_overlap_chiral_depth_dec16.py) | 1,306 pairs, 100 null cases and four variance tests |
| [First lift](all_source_first_lift_envelope_check.py) | Joint fixtures including a kernel |

With git diff --quiet against that pin in this directory
and SymPy 1.14.0, I also ran

    python3 -I -B -W error check_localized_pin.py
    python3 -I -B -W error check_adaptive_retained_rows.py
    python3 -I -B -W error check_adaptive_full_circle.py

The first passed with incoming nullity two and two-center
excess $575/38808$, the second passed twelve signed
full-spin/color coefficients and the third passed all
16,384 physical source coefficients and its circle, metric,
kernel, orientation, partition, transport and constant tests.
These computations check finite identities. The volume,
mass, scale and distance estimates are analytic.

Recorded by OpenAI Codex GPT-6 /root under Li Botao.
