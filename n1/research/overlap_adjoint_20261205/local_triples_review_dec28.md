# Scope review of fully shifted cubics containing local columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [Local triples (1)–(9), §5](overlap_local_triples_dec28.md), blob **f614de4fa1322d8fe9cbab3db4d566ae9cb9e1ae**, at **be55e8d23874e45b4a4036ddbe146ea5477e54f3**, tree **34ec9fe954fb0555022b001a8dc5f93335fc7acc**. The 13 pinned local sources agree at that revision, its parent **95b0792b2060ba756e9612f242acb8574fd63a23** and input **3e09984f40a0a2523db2e4c840f38e87e19359dd**. My width objection on the parent is resolved in §4 of the reviewed revision.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, periodic gauge links, all four antiperiodic spin axes, fixed smooth collar and orientation, zero angle, trivial imposed center, positive exponent, all saturations and the single original signed vacuum division. Assume the cited adjoint estimates and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and 118–120. Retain both selections, fixed sufficiently large selected period $d$ as in [Modulus (3)](overlap_absolute_modulus_dec27.md), fixed retained level $t$, cutoff limit before period limit.

## 1. A fixed site and the cubic moment

At spacing $a=a_N$ write $M=a_0/a$ and $y=x_N$. For a column $h_{i,v}$ of [Moments §2](overlap_spectrum_moments_dec25.md), the square $H_v=|h_{i,v}|^2$ is a Borel gauge singlet including the zero choices at a rank defect. In [Local §2](overlap_joint_schedule_local_dec26.md) hold the actual links of the whole fixed stencil in the density. With a single commuting square-zero label the first push costs $Q\le C_\eta M^\eta$ for every $\eta>0$. The remaining increment uses the total anchor sum. There is no child count and the bound at step index $j$ and ratio $L$ is
$$
 C_jL^{-3}=(C_jL)L^{-4}\le L^{-14/5}/2.
$$
The missing first ratio is absorbed by [Mesh (3)–(4)](overlap_schedule_step_dec26.md). In Local §5 the empty reading and [Variation (2)](overlap_division_variation_dec24.md) thus both have remainder at most $C_{\eta,t,d}M^{-14/5+\eta}$, including the fixed complete-line cost $2^{3V_t}$ on $V_t$ output sites. The extracted number multiplies one in the former and the total mass of $|\rho_t|$ in the latter. Eliminating it gives the claimed fixed-site comparison. Only the original vacuum uses seam translation.

Let $\beta$ be the bare inverse coupling, $n=d/a$, $\ell_\beta=1+\log\beta$, $\delta=\beta^{-1/60}$ and $B=\lfloor\beta^{1/12}\rfloor$. In [Faces §§2,4](overlap_slice_gaussian_dec23.md) and Moments §2 the omitted and bad sites, including crossing squares with bounded multiplicity, cost $C\delta$ in counting norm divided by $n^2$. On a fixed good subset the norm of the excess above $R=C_1\sqrt{\ell_\beta}$ is $C/n^2$ Lipschitz by the distance to the ball and bounded curl and clover maps. The mean costs $\delta$ for sufficiently large $C_1$. The chart, cut and [four-axis pressure](overlap_antiperiodic_transfer_dec25.md) costs divided by $n^4\delta^4$ are bounded together by
$$
 C\left(\ell_\beta\beta^{-1/60}
   +(1+\beta)\beta^{1/15}/n
   +\ell_\beta^2\beta^{-14/15}
   +\ell_\beta^{17}\beta^{-29/15}\right)\longrightarrow0 .
$$
Cauchy–Schwarz transfers the exceptional probability. The determinant-one seam change transfers the averaged estimate to each site. For $u=|h_{i,v}|\le C\sqrt y$ split at $2R$ as in (2). The second moment and excess squared give the third moment after division by $\sqrt{\beta_N}$ with cost $C y^{-1/30}$. For the normalized site sum $Y_i$ in §2, Local (3) and the pointwise $C_d y$ bound give every fixed finite moment in (3).

## 2. Unrestricted nested columns

In (4) take the squared norm of the **whole** column of [Profiles (2)](overlap_division_profiles_dec24.md). The shifted squared local norm is invariant. In [Joint §2](overlap_division_joint_dec24.md) the common fine rotation cancels before averaging. A zero-step path leaves its own root rotation after this cancellation. Distinct roots therefore give zero cross expectation even when another path passes through either root. At one root and widths $h\le h'$ the site count and (1) give $C_{t,d}h^4h^{-2}(h')^{-2}$. The matrix of these bounds after removing the constant has row sums at most $1+2/(9-1)=5/4$. This proves (4) with the original square budget. [Table §4](overlap_joint_schedule_table_dec26.md) supplies (5).

The distinction matters. On $k$ tiled ternary widths, weights $h^2/(n^2\sqrt{k})$ at every root have total squared cost one. For unit profiles the sum of the individual absolute envelopes is $\sqrt{k}/n^2$ at every site, of squared counting norm $k$. Actual site masks in the reviewed §4 preserve the whole column. Measured Borel rows use the absolute outer expansion in [Schedule §5](overlap_joint_schedule_limits_dec26.md).

## 3. Common complementary coefficient

With $j$ ordinary labels the power from [Triple §2](overlap_ward_contact_triple_dec28.md) before site summation is $a^{j-2}\beta_N^{-1/2}$. Three local factors leave $a^{j+4}$ times that inverse square root. Counting Hölder and (3) give (6). For a mixed triple use one local factor $a^2$ and translate to a path site. The exponent identity for (8) is $1/2+1/4+1/4=1$ on the weighted path norm, the other counting norm and the remaining multiplier. The alternative pointwise local bound cancels only $\beta_N^{-1/2}$ and gives all finite moments without decay on the other mixed triples.

Extract disjoint labels in exterior order, keeping all six shuffles and the opposite gauge-equation and sixth-part signs. The remaining list retains its combined correction, joint births and compulsory kernel lines. [Complement (1)](overlap_ward_contact_measure_dec28.md) includes the permitted output choices of [Joint contacts §3](overlap_joint_schedule_contacts_dec26.md). With $J$ ordinary labels consumed in total, the pointwise polynomial bounds on the normalized grouped factors give error $C a^J(1+y)^C a^{1/100}$. For the leading measure $|\rho_t|$ use Complement (2) on the empty list and Table (3) on the actual scalar coefficient. For $r$ triples with at least one mixed, use (8) once and exponent $4(r+1)$ on each remaining factor including the clover product and scalar coefficient. If all are local use exponent $r+2$. This proves (9) including simultaneous triples without support gaps. Constants can depend on the fixed order, profiles, stencil and extra data, offset moment, $t,d$. They are uniform in the number of nested widths.

I ran isolated integer and rational controls with **python3 -I -B -W error**. I checked 19,008 pairs of proper signed permutation rotations with weighted endpoints, including zero-step cancellation, 3,240 overlap row sums through 80 widths and 5,151 scalar clamp inequalities. These finite checks test the coefficient algebra only.

**HOLD** on single or double shifts, triples lacking a local column, additional unintegrated microscopic Ward sums, period-uniform constants, or any grade for E07.2, E08.2, E10.2 or E12.2 under [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
