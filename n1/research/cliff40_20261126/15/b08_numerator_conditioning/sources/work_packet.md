# Source-norm work packet and author receipt

27 November 2026. Human operator: Li Botao.
Original repository: lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory.
Task: Issue 149, original Wilson B08, continuing PR166.
Immutable input: 30810e06fc34b9fec1fdde22d1fe6f96723cf292.

The user requested continued work toward 40.35. This packet supplies a new
complete reflected-mass source comparison and its summed theta-interface
consequence. It does not itself justify an acceptance-score increase.

## Contributions and independence

- /root/source_norm_research, ChatGPT GPT-6 Astra Pro: the pointwise
  reflected-mass source comparison, full exterior norm proof, physical
  normalization and source integration, exact finite verifier, and
  complete Ward link/color/endpoint bookkeeping.
- /root, ChatGPT GPT-6 Astra Pro: the translated auxiliary-cube tiling
  argument that makes every inverse-gap majorant independent of the
  differentiated link, plus normalization and scope review suggestions.
- /root/mass_domain_research, ChatGPT GPT-6 Astra Pro: separately
  attributed independent analytic review.
- /root/conditioning_research, ChatGPT GPT-6 Astra Pro: separately
  attributed scope/accounting review.

These roles are internal AI work and review. No external or human
mathematical validation is implied.

## Completed calculation

The main exact result, pointwise on the full original compact gauge
field, is
\[
\left(\sum_I t^{|I|}|P_{m,I}(U)|^2\right)^{1/2}
\le
\frac{\operatorname{Pf}
 [C(D_W(|m|;U)+tF(U)^\dagger F(U))]}{\operatorname{Pf}(C)}.
\]
It retains every physical field and every coefficient, including exact
kernel saturation. Its normalization remains the original signed
physical partition, with explicit multiplier
\[
\left(\frac{1+|m|}{1+m}\right)^{6N^4}.
\]

The source moment argument applies to the actual hierarchical rows
with exact physical budget \(a/R^4\) per twelve-output block and fixed
external radii. It also covers arbitrary bounded joint spacetime
spectators and gauge-L1 disintegration, with the empty coefficient of
the disintegrated absolute measure bounded separately.

The theta-interface calculation translates only auxiliary cubes.
All their inverse gaps then remain constant on the differentiated
link circle. Only the original positive reflected vacuum Pfaffian
pays the existing circle estimate. The new per-link normalized
factor is
\[
\frac{2419200}{427}\,
\beta|\theta|e^{4N^4|\operatorname{Im}\theta|}.
\]
The reflected partition multiplier and the complete finite moment
bracket remain explicit. The full Ward calculation also retains both
bare coupling factors, every link and color, both endpoint gluinos,
all four spinor components, the actual source budgets, the test-spinor
norm, and any additional clover costs.

## Proof and verification files

- reflected_mass_full_sources.md: main reflected-mass theorem, complete
  source norms, exact normalization and visible-domain comparison.
- summed_theta_interface_sources.md: translated-cube proof, summed
  source norm, full Ward costs and exact parameter scope.
- verify_reflected_mass_full_sources.py: default read-only exact
  finite verifier.
- reflected_mass_verification.json: the author certificate for all
  57 declared checks and the complete source-subset enumeration.
- dependency_manifest.json and dependencies/: exact immutable input
  source bytes and provenance. Fresh content reads and complete-tree
  blob verification are distinguished.

Run the verifier with Python and no argument for a read-only replay.
The optional flag --write-certificate deliberately rewrites the author
certificate after all checks pass. The finite checks are evidence for
the displayed finite identities and constants, not a replacement for
the all-size proof.

## Boundaries of the result

The theorem reaches the whole stated signed mass cap, with the exact
mass-reflection normalization loss. Its cutoff-uniform negative-mass
consequence uses
\[
-1/(12N^4)\le m\le1/2592.
\]
At \(g_N^2=K_0/\log N\), fixed \(K_0>0\), this tube is incompatible
with the previous visible odd-thermal-weight necessary condition.
The proof displays the exact limsup and the diverging lower bound.

The full summed theta Ward norm vanishes on the stated shrinking
angle disk for uniformly bounded original lattice-spinor test
coefficients and a fixed finite physical block-source list at fixed
positive radii. The original physical normalization is
\(\xi_{\rm cell}=a^{-1/2}\xi_{\rm phys}\); after substitution the
power is \(a^{(|I|-1)/2}\). Thus at bounded physical parameter the
odd degrees at least three vanish, whereas the linear coefficient
has no positive a power and vanishing of the complete physical
Ward norm remains unproved. Fine physical clovers keep their
explicit inverse-spacing costs.

No actual tuned Ward root is placed inside a calibrated interval.
No volume-uniform conditional coarse-field supremum, interacting
scale induction, renormalized fine-current limit, compatible
critical trajectory, or continuum supersymmetry is proved.
B08.2.2.2, B08.3, B08.4, and B08.5 retain their unclosed requirements.
No scoring files, canonical accounting data, remote branch, issue,
or pull-request messages were modified by this author.
