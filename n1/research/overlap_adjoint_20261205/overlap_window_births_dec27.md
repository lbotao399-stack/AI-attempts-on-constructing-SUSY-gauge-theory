# Fitted charged pairs at moving insertion levels in the fine spectral resolution

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **7bbd864741e7dbca745d340db1627e0cbf5883cf**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Four-sign regulator §§1–2](overlap_spin_regulator_dec25.md)
  **e659b37f56ac5a4ba1bd13e4b9806ae4b4310ef4**.
* [Four-sign limits §3](overlap_spin_limits_dec25.md)
  **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
* [Signed lifts §§1–4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Running (1), (3)–(4) and §§2–4](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Gaussian response (4)](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.
* [Comparison (4)–(6)](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Mass units (1)–(2)](overlap_window_log_dec25.md)
  **91fa49214216fbdc19f27a2f64f049a6bca1aa07**.
* [Conditioning (4)–(5)](overlap_charged_transport_dec25.md)
  **78d58c4e625f6eebd70bb0d34e15bec3a3627bf3**.
* [Inverse (1)–(4) and §3](overlap_division_inverse_dec24.md)
  **f12ef0115a40495304f9fa842698258455c299b8**.
* [Birth §§1–3](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Comparison of births (1)–(3)](overlap_division_matching_dec25.md)
  **061511da4e56bdaf8803377ff2c4d9539ff4e5ce**.
* [Substitution §3](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Common density (1)–(3)](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.
* [Paired positivity (1)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Mixed (1)–(5)](overlap_window_mixed_dec27.md)
  **d81a56bc8b44ddb2208da0238cea0840ec133e47**.
* [Fine measures §§1–2](overlap_charged_measures_dec25.md)
  **c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc**.

## 1. A bound on the actual change of rows

Take the fixed-order fitted history with the charged tests of Running,
fixed physical period $d=3^i$, fixed $L,h,n_0,x$ after the stated
choices and $a_j=(n_0 L^j)^{-1}$. Take one common history all the
way from $N$ to zero. Use the centered source order of Birth.
For $1\le t\le N$ denote by $C^{[t]}_{j,0}$, $0\le j\le t$,
the inverse on the two charged orientations computed **starting**
with the prescribed insertion at $t$, on that history. Put
$$
 q^{[t]}_j=\frac{a_j^4}{h^2}\|C^{[t]}_{j,0}\|,
 \qquad q_N=q^{[N]}_N,\qquad
 H_t=\left(q^{[t]}_t/q_N\right)^{1/2} D_t^{\rm good} B_t .           \tag{1}
$$
$B_t$ is the actual substitution including the fitted waves.
$D_t^{\rm good}$ multiplies the pair sites by the zero-one
indicator in Birth §1 and is the identity at $N$. On the
latter level $B_N=1$. Write $\|\cdot\|$ for the counting-space
operator norm. Separate the indicator from the letter $D$ for
the microscopic half overlap.

**Theorem 1.** There are fixed $C,b<\infty$ such that
$$
 \begin{aligned}
 C^{-1}\frac{a_j}{1+j}\le q^{[t]}_j&\le C\frac{a_j}{1+j},
      &\|C^{[t]}_{j,0}\|\ \|(C^{[t]}_{j,0})^{-1}\|&\le C,\\
 \|H_t\|^2&\le C\left(\frac{1+N}{1+t}\right)^b.                   \tag{2}
 \end{aligned}
$$
In particular for $t\ge\epsilon N$ with $\epsilon>0$ fixed, the
last bound is uniform even for an unbounded number of blocking steps.
The matrix $H_t$ is real and spin blind. Its rows on a set $S$
of physical positions use only fine slots within distance $C_L a_t$
of $S$. The norm and support bounds hold for each draw, with the
prescribed signs around every cycle.

**Proof.** First use the inverse starting at $N$. By Running (1)
and §2, on any interval the product of the normalized steps $L^3 M_i$
has both singular values comparable to $\beta_j/\beta_k$ on levels
$k\le i<j$. Indeed the sum of the logarithms of the scalar factors
is within a bounded error of $\log(\beta_j/\beta_k)$ and both
eigenvalues have the same bound by the summable wrong-charge estimate
there. The sum and difference basis is orthogonal. Thus on taking
inverses this gives Mass units (1) with condition number bounded on
every interval, on the four-sign history. In particular (2) on the
first line holds for $t=N$, using $\beta_j\asymp1+j$ and
$a_j^3L^{3j}=a_0^3$. This uses the charged part only. The four-axis
comparison uses the constant jet on the lift, with no assumption of
a constant antiperiodic spinor.

Here it matters that the raw stencil at $t<N$ acts on the incoming
ket. We compare inverses including this new first step. Let
$A_i=(L^3 M_i)^{-1}$ on the history starting at $N$, and use a
tilde on the history of insertions starting at $t$. The unmarked data
of the two are identical. Inverse (2) and Birth §2 give
$\|A_i^{\pm1}\|,\|\widetilde A_i^{\pm1}\|\le 2$. By Comparison of
births (1), with $w=3$,
$$
 \sum_{i=0}^{t-1}\|\widetilde A_i-A_i\|
 \le 4+C\sum_{i=0}^{t-2} L^{-(t-2-i)/20}\le C'.                    \tag{3}
$$
The isolated bound $4$ pays for the whole first step. In this
comparison the two input readings at $t-1$ agree. The short columns
below it have zero reading difference before transport. The
contraction (2) of that proof uses the same linear support choices,
and applies with the signed lifts since the paired tags lose both
frame signs and all other changes preserve the absolute norms.
The first-step mask is never differentiated.

Set $P_i=A_{i-1}\cdots A_0$, $P_0=1$, and likewise
$\widetilde P_i$. The relative product $T_i=P_i^{-1}\widetilde P_i$
obeys
$$
        T_{i+1}=(P_i^{-1} A_i^{-1}\widetilde A_i P_i)\,T_i .
$$
Each parenthesis and its inverse differ from the identity by at
most $2\,{\rm cond}(P_i)\|\widetilde A_i-A_i\|$. The condition
number here is the one **already** bounded for birth $N$.
Product estimation by the exponential of the sum in (3) bounds
$T_j^{\pm1}$ uniformly. This proves the first line of (2) since
$C^{[t]}_{j,0}=L^{3j}P_jT_j$. Estimating only the absolute
difference of the two long products by the rough inverse exponents
would lose the factor $1/(1+j)$.

For the wave, Gaussian response (4) gives
$|\zeta_i|\le C/x_i$. Running (3)–(4) give
$h^2 |z_i-\zeta_i|\le (C_A/L)x_{i+1}^{-11/8}+p_i x_{i+1}^{-3/2}$
with $p_i$ bounded by a fixed polynomial in $1+b_i+S_i$ there.
This is the regular comparison of the **fitted** wave including
the error, corresponding to Comparison (5)–(6).
Since $p_i x_{i+1}^{-1/4}$ is bounded we obtain
$|z_i|\le C/(1+i)$. Substitution §3 bounds the norm per step
by $L^{-1/2}\exp(z_i/2)$. Consequently
$$
       \|B_t\|^2\le \frac{a_N}{a_t}
              \exp\left(C\sum_{i=t}^{N-1}\frac1{1+i}\right).
$$
Use (1) and the first line of (2) to get the second. The support
claim follows from the geometric sum of the slot ranges in
Birth §1, in the torus metric. All signs are real and the color
transports and masks act identically on both spin components.
This proves the theorem.

## 2. Domination on the original single Majorana measure

Use a first row $e$ of a paired spin line of either chirality
$\tau$ at a site and color of level $t$, its partner $\bar e J$,
and $J=J_{\rm spin}$. The positive orientation summed at this site
against a scalar profile is
$$
       q_N\tau\sum_e (e H_t X)(\bar e J H_t X).                      \tag{4}
$$
The indicator in (1) squares to itself. Formula (4) is exactly
the one-mark insertion of Birth with signed paired stencil and
reference column $\|C^{[t]}_{t,0}\|(C^{[t]}_{t,0})^{-1}e_\tau$
in the paired orientation convention of Fine measures. There is
no one-label scalar by the discrete chiral symmetry. The change of
reference and its inverse are bounded by (2). For a product with
a second such insertion at the **same** level on disjoint supports
all degree-two preimages and scalar subtractions vanish. This is
the common-diagonal prescription of Fine measures §2 applied at
the sites of the birth. With different levels (4) still defines
literal centered probes on the common ket.

Write $P(f,g)$ for the signed two-line coefficient of Paired
positivity, before division, including both line signs. If $F$
is any fixed first row of one chirality with its partner, then
for first coordinates at birth $t$ in $S$ one has on every draw
$$
   \sum_{e\in S} P(F,eH_t)
   \le \|H_t\|^2
            \sum_{e'\in S^{+}} P(F,e'),\qquad
 S^+=\{x:r(x,S)\le C_La_t\}.                                      \tag{5}
$$
The sum on the right is over the first coordinates in the same
chirality at birth $N$. Indeed the form in the second row is
Hermitian nonnegative by polarization of the nonnegative value
for every row. Compress to the first spin components on $S^+$,
where $H_t$ takes its rows. The left side is the trace against
a positive Gram operator bounded by $\|H_t\|^2$ on that subspace.
The same argument works on the first row with the second fixed.
There is no assumption that the form factors across draws or that
the two maps were sampled independently. One can first restrict
(5) to any kernel type, to any event, or integrate with a
nonnegative history multiplier. No estimate divides by the vacuum
coefficient on a zero stratum.

In particular for two marks at levels $t,u\ge\epsilon N$ the
unsubtracted positive mass of a product region is bounded by
$C_\epsilon$ times the fine mass of the two enlarged regions.
For one such mark beside a fixed pair at levels at most $s$,
(5) and Mixed §§1–2 give the corresponding domination by the
fine mixed mass, with the same $L^1(\lambda)$ cost for a nonnegative
weight on the observed history $A$ through $s$. Here $\lambda$
is the reference law of Common density. These comparisons are
also valid with the left side restricted to singular fields.
The centered fields are evaluated before any mixed raw contacts.

At a common moving level $t\to\infty$, take the fixed reference
columns for the unfiltered coefficients, with separated smooth
profiles for two marks, or a smooth profile and the fixed output
pair. The unfiltered limits agree with the original ones by
Common density (1) at $s$ and the bounded readings below $s$.
The difference costs $C_{s,d}L^{-(t-1-s)/20}$ times the fixed
profile and observation norms for $s<t<N$. In this last comparison
the fixed reference vectors are the same at both births. Passing
to limits of the bounded matrices of (4) permits use of the pure
orientations on a further common selection. This argument uses
neither an independently fitted auxiliary theory nor a new mass.
The estimate for $H_t$ permits a power of $(1+N)/(1+t)$ when
$t/N$ tends to zero.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
