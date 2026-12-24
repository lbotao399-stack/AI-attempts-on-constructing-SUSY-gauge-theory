# Independent scope review of the adjoint overlap physical means

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root/heat_audit, 24 December 2026 UTC.

**PASS. I recommend default complete for adjoint_overlap C14.1 alone.**
This is an internal AI review of the written proof. No external human
refereeing or Lean verification was performed.

## 1. Decision and evidence

I applied map 1.11.0 on main
**d703f1ed914352781f21ef6657534533da415794**.

| Decision input | Git blob |
|---|---|
| [Acceptance §§2–3](../../milestones/spectral_sources_1_11.md) | e7aeffcd442c46a1c6d2d60c6b2eff36f89cb5f0 |
| [Ledger](../../milestones/ledger.json) | 5a50479e5a97341fbc6fd2fd20b554196b3eae2d |
| [Workflow §§2, 5, 12–14, 17](../../milestones/workflow.md) | 4012e1706a82ce0fd4f0f18894ade5ee8477cbc1 |
| [Obstructions](../../milestones/obstructions.md) | 4e008553e54a4c08b4bd954c8d611ed60b26c4ab |
| [Earlier decision §3](../../milestones/spectral_sources_scope_1_11.md) | 847fba996b8c6298572e08428aab29c367501f1e |

The earlier partial decision correctly limited the descending test
to at most one ordinary row. The new estimate treats every ordinary
multiplicity on the descending paths. The historical assessment stands.
The leaf has weight $2/5$. The difference from default partial to
default complete is $1/5$, subject to a separate ledger decision.
The parent earns no additional credit.

| Proof | Reviewed commit | Git blob |
|---|---|---|
| [Vacuum (1)](overlap_folded_vacuum_dec24.md) | 8677082ed82d1ae3e0e450a54f5ed41cae152895 | 750bdd013cb290578631d9e3c767f4c6a417288f |
| [Means (1)–(7)](overlap_folded_means_dec24.md) | 4351caeae9a66ed6001991811f0010a789bba847 | 9a9724ceb3d332ff86eafeb3b1bb0f3c03dca5db |

I checked the final proof at **4351caeae9a66ed6001991811f0010a789bba847**.
The change from **b7448b2c6a11c5fe0f6b0e60ec1be12cd34e703e**
clarifies the extra hypothesis for continuum quadrature.

## 2. Dependency checks

| Reviewed proof stage | Commit |
|---|---|
| [Bands](overlap_folded_bands_dec24.md) | 39e8b46ba93e8a0687697ecda51b8ce117afb108 |
| [Transport](overlap_folded_transport_dec24.md) | 1f7c7009d5b7334f73008099865a41149c01a944 |
| [Heat](overlap_folded_heat_dec24.md) and [contracted trace](overlap_folded_trace_dec24.md) | 4f75f38459594ba9c1081103a9c642b4947cb5fc |
| [Force](overlap_folded_force_dec24.md), [iteration](overlap_folded_iteration_dec24.md) and [pair](overlap_folded_pair_dec24.md) | de35bd598a40ecf014d247cadec9ebd8de7cbaf7 |
| [Locality](overlap_folded_locality_dec24.md) and [scale changes](overlap_folded_scales_dec24.md) | e0a467a4f87b4fea2e90a581f49acd372b397175 |
| [Depth](overlap_folded_depth_dec24.md) | b1cfa4f32916622cd846b92ce611b3d7d0aeab85 |
| [Patches](overlap_folded_patches_dec24.md) | 7e28077015cf0589e6b0687f818d2b998e86a55c |
| [Divergence](overlap_folded_divergence_dec24.md) | 215f132b325e4582dce2f85bf2427f523bdbdabe |

The [reflected count](overlap_folded_count_dec24.md) and
[end estimates](overlap_folded_ends_dec24.md) are separate supporting
results. My decision uses the local bands and velocities and requires
no transmission estimate across a whole half.

In the local smoothing notation of trace (12), the variation keeps
$r q^2/a$ with $r$ the heat length, $q$ the field bound and $a$ the
smoothing length. In pair §§3–4 the short outer step on a long inner
step costs a power $2+1/25+13/16=1141/400<29/10$. A triple saves
$1/25$ in the exponent. I checked the fixed real coefficients,
the deterministic derivative slots, the six output differences
and the half-time split at a scale increase. The inner scalar is
held fixed when differentiating at each inner time.

In depth (5) the final length $D$ of a consecutive string costs
$D^8$ once for the entire string. At depth $12000$ the two upper
exponents for at least twelve longer-force steps and fewer than
twelve, respectively, obey
$$
 -\frac{99995497}{25000000}<-\frac72,\qquad
 -\frac{26598650399}{7500000000}<-\frac72 .
$$
At inverse coupling $\beta$ the removed constants gain
$\beta^{-1/50}$ even where the mask changes. The remaining costs
include the mask derivative in Haar divergence, the collar derivative,
both orders of the force lengths, rejected neighbors, shared
endpoints at scale changes and the last endpoint.

I checked the following earlier inputs on the main commit of §1.

| Input | Git blob |
|---|---|
| [Physical comparison](overlap_thermal_flow_comparison_dec24.md) | 24c348dbb979c0f515eec12422522ff5ef82ed31 |
| [Positive descent](overlap_thermal_probe_descent_dec24.md) | 8c0feeb4815a0afa761d90863f6aa5916f72fa08 |
| [Positive test](overlap_thermal_probe_positive_dec24.md) | 2d6cd1fbc6169a77f8a8273537ee0df57f116613 |
| [Transverse columns](overlap_thermal_probe_rows_dec24.md) | 521d1362c67cdde2541067c95d368d1cf3b06475 |
| [Mixed error and series](overlap_thermal_probe_series_dec24.md) | 7e962b7a8a9e631dfca1c35b21cd3c7dbed09f3e |
| [Gauge law](overlap_thermal_rows_gauge_dec23.md) | 2decb415dbfb49fcade8038dcfcde7b4dcac35b5 |
| [Connections](overlap_thermal_rows_frames_dec23.md) | 80bd540f3ca0778c4443105c2982e1c28be27f10 |

The review extends to the uses of the [floor](overlap_path_floor_dec20.md),
[frames](overlap_path_frames_dec20.md), [perimeter](overlap_path_perimeter_dec20.md)
and the rank, translation, chain, bridge, entropy, passage and projection
estimates behind these inputs. I checked their hypotheses for this
application. I did not independently recertify the entire imported
November corpus.

## 3. Original law and mass range

I checked the [single adjoint Majorana integral](measure_and_chiral.md)
with the positive Berezin exponent, fixed charge matrix $C$, both
chiralities, periodic gauge links and spatial spin, antiperiodic
temporal spin and [smooth gauge collar](gauge_weight.md).
For ternary width $b=3^j$ at level $j$, spacing $a$ and physical
side $d$, the [prescription](overlap_thermal_rows_target_dec23.md)
gives the lattice side $N$, volume $V$, coupling parameter $\beta$
with its allowed fixed $\xi$, logarithm $\ell$ and mass range for $m$,
$$
 \begin{aligned}
 a&=(32b)^{-1},\qquad d=1\ \text{or}\quad
 3^{\lfloor\log_3(1+\log(1+j))\rfloor},\qquad N=32bd,\quad V=N^4,\\
 \beta&=\frac3{\pi^2}\log(1/a)+\xi e^{-(32b^2)^8},\qquad
 \ell=1+\log\beta,\qquad a/\sqrt\ell\le m\le a .
 \end{aligned}
$$
The mass $m$ is common to the action, equation, contact, covariance
and vacuum $Z_m$. At the lower endpoint $m/a=1/\sqrt\ell\to0$.
Both geometries have equal sides.

In vacuum §1 both integral estimates retain the discarded bands and
the same extensive constant $c_\beta$. It cancels in the ratio.
The smooth event supplies a lower integral inside the original
normalization. The upper estimate remains unrestricted. With
$0<b_0<\pi^2/3$, comparison mass $v=e^{-b_0\beta/2}$ and
$\epsilon=10^{-8}$ the floor at zero and monotonicity give
$$
 0<Z_0\le Z_m\le Z_v,\qquad
 0\le V^{-1}\log(Z_v/Z_m)\le C\ell^C\beta^{-3-3\epsilon}.
$$
Here and in estimates below $C$ denotes a bound as in the proof.
For the Pfaffians $p_0,p_v$, expectation under the normalized massless
law gives $\mathbb E_0(p_v/p_0)\le Z_v/Z_0$ on $p_0>0$. This suffices
for Jensen even when $p_0$ vanishes on a set of positive Haar measure.
I checked the restrictions in G01, G04, G07, G22, G28 and G31.
The proof uses neither a raw massless sixth moment nor a transfer
of a gap from the auxiliary law.

## 4. Independent source choices, coincidences and variation

Each tag in the fixed compact physical box chooses a nested fixed
width $3^l/32$ on the [actual descending grid](uv20_exact_blocking.md)
and a descending, four-run or six-run path of means §1.
Tiling requires integer $l\le0$ for $d=1$ and allows every fixed
integer $l$ eventually on the expanding sequence. I checked the
counting powers $a^{3/2},a^{5/2}$ and the negative
[equation–equation subtraction](physical_gluino_equation_contacts.md).
For tag labels $i,j$ with transported columns $v_i,v_j$ of means §1
and massive half overlap $D_m$, the upper blocks in equation-first
source order are
$$
 0,\qquad v_i^T C^{-1}v_j,\qquad a v_i^T D_m^{-1}C^{-1}v_j .
$$
The undivided coefficients include fields with a kernel of the
massless half overlap $D$.

For $t=m/\sqrt{1-m^2}$ the rescaled inverse $G=mD_m^{-1}$ satisfies
$G^\dagger G=B_t=t^2/(D^\dagger D+t^2)$ including the kernel.
Write $\mathcal X_{b'}(t)$ for the maximum expected positive reading
of a unit-bounded deterministic profile in a cell of lattice width
$b'$. The maximum is taken after expectation. With
$L=\lceil\beta\ell^2\rceil$ and $u$ the least ternary power at least
$\beta^{1+\epsilon/4}$, eventually $4L\le u\le b'\le N/32$ and
$u^4\le81\beta^{4+\epsilon}$. Vacuum (1) and the descent yield
$$
 \begin{aligned}
 V^{-1}\mathbb E_m\operatorname{Tr}B_t&\le C\beta^{-4-2\epsilon},\\
 \mathcal X_u(t)&\le u^4V^{-1}\mathbb E_m\operatorname{Tr}B_t
                  \le C\beta^{-\epsilon},\\
 \mathcal X_{b'}(t)&\le C\ell\beta^{-\epsilon/8}.
 \end{aligned}
$$
This gives means (4) for each descending choice. The transverse
estimate covers the other two choices with the same column bound.
In (5) orthogonality controls the absolute sum over arbitrary spectral
parts before averaging. One ordinary pair is estimated in expectation
and every remaining pair pointwise. Four kernel slots can contribute
$m^2m^{-2}=1$ before averaging. This case stays in the estimate.

For complex bounded deterministic profiles $f_i$ with exterior
radii $r_i\ge0$ and any fixed finite $R$ require
$\sum_{i\ {\rm tags}}r_i\|f_i\|_\infty\le R$ in each list.
The entire ordinary surplus in the product-radius norm, including
arbitrary coincidences, is bounded by
$$
 C_R(a/m)\sqrt\ell\,\beta^{-\epsilon/16}e^{C_R(1+a/m)}
                 \le C'_R\beta^{-\epsilon/32}.
$$
This last absorption uses $a/m\le\sqrt\ell$. The variation estimate
in (7) uses a single fixed terminal graph for all observations and
mixed connectors. Distinct subedges carry product probability Haar.
Repetitions share the same variable, reversals invert it and
subdivisions retain the ordered product. Two descending paths leave
their upper connector. Four-run paths leave direction 1 and six-run
paths direction 2 when the other corner coordinates agree. The
remaining cases, including distinct path types, give zero.
Doubling the radii bounds the tail from degree $n$ by $C_{2R}2^{-n}$.
Finite exhaustion permits countable summable lists.

The bounded-profile claim uses discrete mixed sums. Physical quadrature
adds a bound on the weighted cellwise Lipschitz constants in each
list. At $m=0$ the bounded vacuum trace and balanced undivided
identities remain available. I make no all-surplus endpoint claim.
The decision excludes off-grid or arbitrarily changing routes,
independent blocking noise, critical tuning, C14.2, full C18,
D05 and the interacting continuum and supersymmetry claims.

## 5. Finite checks

I read the transport checker at **3570ef949fb1a8abea54ee78602a72b396abd21f**,
blob **0b9e7076f393a4d2396e9a438b219f33b58032cd**. I ran it at that
commit and the five earlier scripts at the final proof commit of §1.
From the repository root, with the indicated revision and script,

    git show "$revision:n1/research/overlap_adjoint_20261205/$script" | python3 -I -B -W error -

| Checker | Passed |
|---|---:|
| [Folded paths](check_overlap_folded_dec24.py) | 77,713 |
| [Transport](check_overlap_folded_transport_dec24.py) | 14,023 |
| [Thermal descent](check_overlap_thermal_descent_dec24.py) | 19,440 |
| [Thermal probe](check_overlap_thermal_probe_dec24.py) | 42,653 |
| [Thermal rows](check_overlap_thermal_rows_dec23.py) | 95,146 |
| [Floor](check_overlap_path_floor_dec20.py) | 18,471 |

The transport checks cover rational exponent endpoints, all 12,001
counts of longer-force steps, finite interval telescoping and force
assignment, quaternion tangent, bracket and mask signs, and a 12-slot
overlap-circle example with four kernel slots. The example tests
algebraic saturation. These checks neither sample the physical law
nor prove the uniform analytic estimates.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao.
