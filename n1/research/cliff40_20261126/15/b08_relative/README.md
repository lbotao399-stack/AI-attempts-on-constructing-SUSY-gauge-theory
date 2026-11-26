# B08 continuation: complete relative Gaussian response and the original Ward remainder

26 November 2026, America/Los_Angeles. Human operator: Li Botao
(`lbotao399-stack`). AI system: ChatGPT, GPT-6 Astra Pro, coordinating
`/root` with separately tasked `b08_direct_ward`, `b08_fixed_rate`,
and `b08_new_scope` agents. Task `cliff40-15`, Issue149, continuing
the original physical B08 work in Issue104 and PR166.

Main inspected: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
Own input and parent scientific packet:
`0b83f55fcd615546352215349b2bf361a5dc6a58`.
Bounded output: `n1/research/cliff40_20261126/15/b08_relative/`.
The original Ward condition and source attribution remain those of
PR75, Claude Code (`claude-fable-5-2`) under Li Botao.

**B08 remains open. The accepted Wilson score remains 40.**
This packet proves new uniform reference estimates, an actual
conditional defect estimate, a finite-volume canonical-source result,
and a limitation of a proposed determinant-positivity argument. It
does not claim the required interacting critical trajectory.

## Results and exact domains

| Proof | New exact result | Domain and remaining condition |
|---|---|---|
| [Thermal Gram bounds](free_gram/thermal_gram_bounds.md) | Complete retained covariance Gram constant less than `4/3`; first and second bare-mass derivative constants less than `3` and `10`. All thermal momenta and all 81 forest aliases are retained. | Identity-link canonical forest reference, every compatible period and `|m|<=1/2592`. Arbitrary flat holonomies are not included; an explicit charged thermal kernel explains why. |
| [Relative Gaussian response](relative/relative_gaussian_ward_response.md) | Complete normalized Gaussian integration is contractive at retained radius two. Its first and second mass-jet norms are at most `9/8` and `201/32`, with the same constants for any finite number of independent copies. Exact raw-current determinant error and marked-error transfer retain every scalar and source contact. | The reference theorem is uniform. Applying its determinant comparison requires the displayed complete interacting source-factor and marked error bounds. The actual finite-volume corollary uses precisely the canonical source family and joint domain already admitted by PR173. |
| [Complete Ward remainder](ward/complete_ward_remainder.md) | The original `B_0` minus its exact first gauge derivative has the complete `g^3` conditional bound, with the original point-split cubic retained separately. All 2592 literal words, the full 192 coefficient budget, the zero first Bianchi derivative, and rank-eight link derivatives are computed. | Actual first canonical law at the identity coarse center, all fine compact fields, full original Berezin saturation, signed mass cap and the admitted coupling domain. This is an absolute remainder bound; the original conditional kernel variation and the full coarse integral remain. |
| [Signed energy ordering](determinant/thermal_alignment_obstruction.md) | The actual interacting spectral determinant is reorganized into its complete signed energy-ordering terms. A separate full 4096-state thermal example has positive current Gram data, positive electric and magnetic fractions and positive electric contact, but an exact zero mixed Ward determinant. | The spectral identity concerns the original Wilson sources. The finite thermal example is an auxiliary counterexample to an inference from positivity; its source marks are not asserted to be Wilson clover operators. |

## Calculation connecting the reference estimates

The complete thermal sums obey

\[
 \frac1{N^4}\sum_p\frac1{\widehat p^2}\le\frac{15}{16},
 \qquad
 \frac1{N^4}\sum_p\frac1{(\widehat p^2)^{3/2}}\le\frac{17}{32}.
\]

Here the temporal momentum is antiperiodic, and no zero mode is
removed. The full signed-mass Wilson symbol satisfies

\[
 D_W(1,m;p)^\dagger D_W(1,m;p)
 \ge\frac{2591}{2592}\widehat p^2 I.
\]

Combining every alias of the exact forest average with
`D_ref^{-1}=(I+Q D_W^{-1}Q^dagger)/3` yields Gram constants

\[
 \frac13+\sqrt{\frac{2430}{2591}},\qquad
 \frac{7290}{2591},\qquad
 \frac{153}{16}\left(\frac{2592}{2591}\right)^{3/2}.
\]

The complete source-coefficient norm uses retained radius two. An
affine covariance marker therefore has radius `8/9` for the first
mass jet and `4/15` for the single second-covariance derivative.
The full polynomial chain rule gives

\[
 \|\partial_m\mathcal G_m\|\le\frac98,
 \qquad
 \|\partial_m^2\mathcal G_m\|
 \le\frac{15}{4}+2\left(\frac98\right)^2=\frac{201}{32}.
\]

These are uniform real jets. The actual complex free mass poles
approach zero as the period grows, so this calculation does not
assert a uniform physical complex-mass disk.

For the already admitted PR173 canonical source family, its complete
joint logarithm bound `b V_c/2` implies, when `b V_c/2<log 2`,

\[
 \left\|\frac{\mathcal Z_{\rm conditional}(\eta)}
                    {\mathcal Z_{\rm conditional}(0)}-1\right\|
 \le e^{bV_c/2}-1,
 \qquad
 \frac{\mathcal Z_{\rm conditional}(0)}{H_{\rm lift}Z_{\rm ref}}
 \ge 2-e^{bV_c/2}>0.
\]

The norm includes every admitted source, mass and coarse coefficient.
This is a finite-volume conditional theorem, with the full fine
compact domain integrated. Its parameter ordering remains the
original one. Enlarging the volume by choosing a different `b` also
changes the admitted coupling and source/coarse radii; it does not
admit the prescribed logarithmic coupling sequence by itself.
Curvature-dependent Ward tags require their complete row/rooted
admission before this canonical-source corollary applies to them.

## The original physical remaining estimate

The common physical partition cancels from

\[
 \mathfrak m=
 \frac{\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2}
      {\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1}.
\]

No separate quantitative physical partition lower bound is added to
this ratio problem. The actual raw current denominator and its
complete relative response still need control at the signal scale
on the required interacting mass interval. The direct original RC
uses fixed bare `g_N^2=K_0/log N`. If using the separately stated
fixed-output variant RC', retain the exact direction

\[
 \partial_m-
 \frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta.
\]

Neither its actual output coordinate nor the mixed response is
supplied by a free covariance calculation. The complete fine/coarse
source dictionary, trajectory domain, endpoint signs and physical
slope remain required in their original scopes. A rooted one-copy
bound that becomes `b V_c/2` after a global sum is not already the
relative error for separated physical currents.

The original Ward identity conditioned on a coarse field contains
the full extra mark `g Q_xi(prod K_g)`. That mark cancels after
integrating every normalized coarse kernel. It cannot be discarded
while using the single-center conditional `g^3` estimate. This is
the precise place where the present defect calculation and complete
renormalization control still have to be joined.

## Verification and reviews

Run from this packet:

```sh
python3 -I -B reproduce.py --check
```

The four exact verifiers and their certificates are included with
immutable source copies. The analytic all-period arguments and the
finite computations have distinct stated scopes. Component reviews
are by agents distinct from each component's author; the packet
scope review is separately attributed. These are internal AI
reviews, not external human refereeing or Lean verification.
The actual replay environment was Python 3.12.14 and SymPy 1.14.0.
The final manifest and integration receipt record the reviewed bytes.
The [review path conventions](REVIEW_PATHS.md) record two byte-preserving
relocations and the bases used by the unchanged review receipts.

## Continuation

Use the complete physical-source comparison in the relative-response
proof, including its moving-reference residual, to seek a connected
interacting error at the original current signal scale. The new
Gaussian bounds remove the former reference-saturation volume loss;
they do not supply summability of the interacting mass-relevant
quadratic term. The full `g^3` source remainder gives a concrete
marked insertion to price in that connected estimate.

For the older two-step alignment route, the later cross-family AI
review on PR166/Issue149 identifies the fixed-terminal bad-bond
penalty as noncontractive at comparable successive couplings.
That older proposed next step is not an admitted supplier here.
Any downstream Haar-shift repair must control the complete signed
source weight and its marks on the same law before it is used.

New PR163 results at `cb42657a04e4ddb13705170ed28ee989872bb78f`
already include the finite-period42 fixed-bare slope and
log-coupling response calculations; this packet does not claim
them as new. Their finite-period scope does not supply the
cofinal interacting trajectory required for B08.
