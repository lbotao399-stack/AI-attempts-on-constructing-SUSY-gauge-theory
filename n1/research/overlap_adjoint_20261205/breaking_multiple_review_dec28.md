# Scope review of simultaneous original equation and breaking rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [Products (1)–(6)](overlap_breaking_multiple_products_dec28.md) and the joint grid prescription of [Limits (1)–(7)](overlap_breaking_multiple_limits_dec28.md) under the stated inputs. **HOLD** on inferring full E07.2, E08.2 or E10.2 solely from this packet. I make no grade decision.

I read the eleven additions of [PR 1180](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1180) at **3acbe2ea6d001e3da20cd78720efed7f0040a798**, tree **1ba02fc02095bb7aece98165b76859ea55d9c38d**, parent **8e2ab7d2bd8d03bf5025e66be37493d544f330ec**. They agree with **ea762db62b75df308161ff2530a028fa93e2e8fe**. The stated inputs are **099b60a8552f05b6741ddae4538ebc90348ce12e** and **5037e2d94b340c8c76e82d4bbb906e989829982a**. I reviewed the [one-row decay](overlap_deletion_scalar_dec28.md) separately. I did not author the new proofs. I used the cited adjoint estimates and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, as analytic inputs.

Keep the selected massless SU(2) adjoint Majorana half-overlap, periodic links, four antiperiodic spin axes, zero angle, trivial imposed center, fixed smooth collar, positive exponent, orientation, all saturations and one original vacuum division. Retain the almost-every-coupling and zero-energy selections. The list and the smooth test bounds are fixed. The cutoff limit precedes the selected period limit.

## 1. Several forces at a single face

I checked [Startup (1)–(5)](overlap_breaking_multiple_start_dec28.md) against [the weight](gauge_weight.md), [the centered rows (1)–(3)](overlap_complete_breaking_dec26.md) and [the first-step bounds](overlap_schedule_breaking_dec26.md). For the bump $f$, the argument $t$ of its exponential gives a derivative cost $C_k t^{-2k} e^{-1/t}$. For the convolution $w$ on probability Haar, use $f\le1$ and concavity on the product. Thus for $r$ occurrences at a single face and $k$ additional derivatives the common weight gives
$$
 \left|\partial^k\left(w^{1-r}
    \prod_{\substack{1\le i\le r\\\mathrm{force\ occurrences}}}
                      \mathcal X_i w\right)\right|
 \le C_{r,k}\max_{r\le j\le r+k} w^{1-j\epsilon}
 \le C_{r,k} w^{3/4},\qquad
 \epsilon=\frac{1}{4(r+k+1)} .
$$
Here $\mathcal X_i$ is the actual incident link derivative. Each derivative of the prefactor raises the number $j$ of differentiated factors by one. The estimate on the next derivative proves smooth extension by zero. On the discarded region $0<w\le e^{-y^2}$ with $y=x_N$ this leaves $e^{-y^2/4}\sqrt w$. Each independent copy in a connected expansion owns just one weight per face. One cannot take the supremum of each logarithmic derivative separately at the edge.

The Wilson price remains available. One failure is paid per distinct assigned site, with at most a fixed list of incidences. Anchoring a chain in either direction at a hit costs a linear factor in its block count. The exponential reserve pays the chain lengths, cover costs and fixed derivatives before dropping hit constraints. This explains the extension to multiple stencils at a common failed face. It gives no bound uniform in the number of insertions. These are centered products with the internal contractions of (9a), as distinguished from composing transposed variations that differentiate earlier rows.

## 2. Ordered sublists and scalar subtraction

In [Expansion (1)–(5)](overlap_breaking_multiple_rows_dec28.md), the coefficient of the gauge equation cancels in the gluino row since $\lambda_N(U_*)q_N Z_N=a_r^4\alpha_2$. The remaining coefficient is exactly $\beta_N(U_*)$. Use the fixed detector for each chirality. The bounded coefficients are outside the expansion in the seven differences. The two rooted summations by parts cancel after the full sum in one independent argument. They remain in the estimates of its descendants. This agrees with [Projection (3)](overlap_curvature_projection_dec27.md), [Parts (2)–(3)](overlap_schedule_regulator_parts_dec27.md) and [the current matrix](overlap_original_current_matrix_dec27.md). A central derivative acts on the original profile before merging any positions. The ordered source permutation is used once with $(-1)^{j(j-1)/2}$ for $j$ odd labels.

In Products §§2–3 a mixed set $I$ contains a difference. For the weight $w_I$ there, [the ordinary product recursion (4)–(7)](overlap_schedule_products_dec26.md) applies with the same test orders. The $L^4$ children cancel the inverse placement factor $L^{-4}$. Give just one part of each forcing partition the gain $\omega_l=M_{l,N}^{-1/20}$ of the chosen difference, where $M_{l,N}=a_l/a_N$. The downward multiplier apart from the pre-ratio constant is at most $L^{-1+1/20+1/20}=L^{-9/10}$. The upward sum uses $\omega_i\le\omega_l$ on ancestors $i<l$. A mixed block has only **one** guaranteed gain, even if several differences enter it.

For an even list of nonnegative weight the scalar Taylor remainder through $w_I$ gives the power
$$
 4+(w_I-4+1/20)-(w_I+1)=-19/20 .
$$
At negative weight integrality gives $w_I+1/20\le-19/20$. Absorb the block logarithms in $1/20$. Then
$$
 \sum_{\substack{0\le l<N\\\mathrm{steps}}}M_{0,l}^{-9/10}\omega_l
 \le M_{0,N}^{-1/20}\sum_{\substack{l\ge0\\\mathrm{levels}}}3^{-17l/20}
 =\frac{M_{0,N}^{-1/20}}{1-3^{-17/20}} .
$$
The fixed pending lower-level terms use their own bounds. For [translation correction (2)–(6)](overlap_schedule_translations_dec26.md), take the logarithm of the scalar source polynomial $Z$ with $Z(0)=1$ in the finite source algebra. The change of exponent is $(P_N-1)\log Z$ by covariance of the nonscalar start. Every partition of a mixed list in that logarithm still contains a mixed sublist. Averaging translated tests in a fixed enlarged box preserves its estimate, also on exponentiating back into the observed polynomial.

Independently of this one mixed gain, each $Z_N\mathcal E_1$ brings its own external multiplier $Z_N/\beta_N(U_*)$ by Expansion (3). Scaling any marked square-zero source by its multiplier commutes with every multilinear recursion, scalar Taylor subtraction, finite logarithm, translation average and exponential. Every surviving monomial contains that source once, including when it is in a numerical sublist. Thus $j$ such slots give $C_{\epsilon,s,d,q,I} x_N^{-j/6+j\epsilon}$ on the completed unmeasured coefficient at fixed observation $s$, detector $q$ and period $d$. Separated row supports give the actual centered product once the finite shifts fit the margins. At a collision only the completed sum has this bound.

## 3. Several separated actions on one history

In [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md), each isolated odd block has odd pair count in exactly one complementary positive reading. The gain for that charge before the square root is the power $14/5$ of [Windows (4)](overlap_reconstruction_windows_dec27.md). A connected term meeting two separated blocks pays the spare cover before raising the radii. This excludes a neutralization of two odd counts on a surviving connected increment. Products of disconnected terms stay in the exponential. The order of the estimates matters when the total count is even. The [block bound (4)](overlap_reconstruction_tied_dec27.md) counts target coordinates on the three lists, with a fixed loss per slot. The long displacement tail pays the ordering cost of the polynomially growing degree.

In [Release (1)–(4)](overlap_breaking_multiple_release_dec28.md) the success at one ancestor includes **all** its descendants before taking norms. The comparison at each cut keeps the other groups on the same integration. The charge gain $7/5$ against the singleton power $1/2$ gives $-9/10$ on a selected group. Even with several failures at one level, one required failure pays $L_{l+1}^{4p}$ for fixed row count $p$ by [Flags (4)–(6)](overlap_reconstruction_flags_dec27.md) and Windows §1. Omitted success levels are finite in number. The restoration cost uses the original window count, with inspection and exclusion radii chosen afterwards.

For [Averages §§2–4](overlap_breaking_multiple_averages_dec28.md), the fixed physical margins allow at most one near row per class. The geometric mean keeps charge power $7/10>1/2$, so the remaining power is $-1/5$ per action. The comparison of [Sites §§2–4](overlap_breaking_multiple_sites_dec28.md) fixes all embedded output sites, keeps scalar entries on marked windows without singlet cancellations and spends the extra growth only on the comparison error. In [Columns §3](overlap_breaking_multiple_columns_dec28.md) a localized label uses the total sum while other local directions use their hit bounds. The smallest remaining power before the scale losses is $7/10-3/5=1/10>1/11$. These qualifications are needed for full variation on the retained arguments.

## 4. Measured coincidences and boundaries

[Contacts (1)–(5)](overlap_breaking_multiple_contacts_dec28.md) preserves the entire scalar pair factor and the shared birth coefficients. Its site mask acts only on unpaired columns, including at positive widths. With a nonempty unpaired set the direct hit vanishes on the short chains. For a cycle of endpoint witnesses the free smallest side costs at most $h_{\min}^4 h_{\min}^{-2} h^{-2}\le1$ with $h\ge h_{\min}$. A free path retains power at least $1/2$ before losses. A purely local nonempty list has at least $4/5$. This leaves the stated $a^{1/4}$ with $a=a_N$. The scalar comparison uses the bounded measured variation after integration.

In Limits (4)–(5) an untouched position cancels between the two current terms. At an incidence the second current differentiates the whole resulting test, including the site mask and pair factors. A zero right column must retain its identity branch. With fixed resolutions the surviving microscopic positions have positive gaps. Terms containing a residual then have the estimate (6). The empty residual set gives the current prescription, with the same differentiated scalar terms. The limits in table order are $0,J(\partial f),-\ell^k J^\flat(\partial f),-J(\partial f)$ in each slot of the single ordered physical tensor, with the common measured factor. Here $J$ is the current, $J^\flat$ its gamma trace projection and $\ell^k$ the six limiting weights. The signed sum is consistent with Limits (3).

The constants of (6) may depend on the retained level and resolutions. I infer no rate uniform along their diagonal. Fixed-anchor fermion rays, separate limits of removed measured contacts and equality of other collision prescriptions are outside the proof. Against [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**, the complete physical reconstruction and curvature comparison, the full source-family remainder and the identification of every required equation contact cannot be inferred from these restricted estimates alone. No physical gap follows.

## 5. Finite checks

I used Git object reads and ran [the checker](check_overlap_breaking_multiple_dec28.py), blob **1b1b66cbdedb55f1ec81bb80ce3c972b81bed830**, on the 69 distinct pinned files in isolation using Python with **-I -B -W error** and runpy. It passed 58,613 checks in 49 groups. Independently I tested six ordered odd variables, four different scalar subtractions and arbitrary auxiliary coefficients over the rationals. All 1,536 coefficient comparisons preserved the individual scaling factors through logarithm, averaging and exponentiation. Leaving the scalar subtractions unscaled failed the control. For $w=e^{-1/t}$ on $t>0$ I also checked 49 symbolic derivatives of the repeated force expression through seven hits and six further derivatives. This last test concerns the flat bump model. The convolution bound and the uniformity statements use the analytic arguments above.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
