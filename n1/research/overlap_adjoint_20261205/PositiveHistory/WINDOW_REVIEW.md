# Independent scientific review of the window supplement

**ACCEPT as conditional analytic research.** Issue 305, PR 1649, task `overlap-adjoint-20261205`, adjoint overlap. No blocking objection remains in the stated scope.

I reviewed `n1/research/overlap_adjoint_20261205/PositiveHistory` at `f9364a08940e518db64af68db46d4273f0f41e16`, tree `2a56097163e1b390fd161ad403d869a7624b8ac3`. I verified its direct successor `218c31d4007bc8d2b9e3f91133f2066ac51b664f`, tree `e4e9bbf4da46be5f7bbeb1251c437726ea8a4d82`. The full intervening diff changes only display delimiters and spacing in `windows.md`. Acceptance applies to both.

I am a separately assigned AI reviewer under the same operator and in the author's model family. I reviewed Ordinary, Heights and the earlier PositiveHistory result. I did not author the supplement. I suggested the increasing-schedule citation and the display correction. No cross-family or human endorsement, formal extension or grade decision is implied.

## Calculation and scope

1. **Law and supports.** Use Law (1)–(3) on its undisplaced positive branch, one physical vacuum $p_m$ with $m=a\rho$, and the actual measured birth $t$. For each whole singular projector $E_c$ the massive squared height is $d_c^2=m^2+(1-m^2)c^2$. Between opposite chiralities the unit vanishes. Between equal chiralities $K_m^*=\Gamma K_m\Gamma$ identifies the projected entry with its Hermitian part. Thus for the unscaled centered covariance $K_m C^{-1}$ the two bounds per product of projected row norms are
$$
\frac{c}{d_c^2},\qquad \frac{m(1-c^2)}{d_c^2}.
$$
With $x=c/a$, their multiples by $a$ are bounded respectively by $x/\rho^2$ everywhere and $1/x$ at positive $x$ for opposite chirality, and by $\rho/x^2$ at positive $x$ for equal chirality. This proves both rows of the table, including the zero opposite entry. Parseval and AP Raw (3) give $C_d y/\log y$ per supported ordinary pair. In the second variant the allowed height factor increases by $\sqrt y$ and a restricted marked row saves exactly that factor. The partner can remain at $C_d\sqrt{ay}$. A pair touching an unrestricted mark costs $C_d y/\rho$. Output partners have no height restriction and use the separate output cost.

2. **Stopping.** For $b$ ordinary slots and $q$ occupied output slots, exposing $j$ ordinary pairs and $h$ ordinary-to-output pairs leaves $i=b-2j-h$ ordinary slots. The first remaining mark determines the order. Choosing and pairing the vertices gives $b!\binom qh/(i!\,2^j j!)$ as an upper bound for each assignment of types. Two marked ends on one edge require the same height. Different edges can use the same height independently. Arbitrary measurable joint masks of modulus at most one can be dropped in the absolute bound on the exposed data before averaging. The remaining Pfaffian stays intact. The path and profile sums within a measured row precede the bound.

3. **One integrated gain.** Let $k$ count unrestricted marked positions. At most $k$ exposed ordinary edges need the higher price. For $i\le k$ one exposed edge exists even at $i=k=0$. Heights (3)–(4) uses Ordinary (2) at degree two without a held path spectator. It gives $a^{1/2000}$ times the normalized partner bound on this edge. Ordinary §4 gives the pointwise exterior determinant bound on the remainder. The cap (1) yields
$$
a^{1/2000}(y/\rho)^{k+i/2}
\le a^{1/2000-3/12000}=a^{1/4000}.
$$
The additional factor $y/\rho$ covers the ordinary partner. For $i>k$ use Ordinary (1) on the remaining uncut monomial with its sole $p_m$, retaining only pointwise estimates on the exposed edges. With $\varepsilon=10^{-9}$,
$$
a^{\varepsilon i}(y/\rho)^k
\le a^{\varepsilon(i-k/4)}
\le a^{3\varepsilon i/4}.
$$
Both branches keep every factor on one history. Neither multiplies two integrated estimates.

4. **Radii and incidence.** The input price $R^b/b!$ cancels the numerator factorial. The $3^b$ marking choices and $2^b$ chiral choices enter fixed constants per slot. The $j!$ produces $\exp(C_{d,R}y/\log y)$ and the $i!$ gives a convergent series since $9/10<1$. At fixed period, $q\le C_d\sqrt{\log y}$ and Law (2) make the logarithms of (6), (9) and $y/\rho$ negligible against $\log(1/a)$. This leaves $a^{\varepsilon/2}$ for the centered part. Heights §4 and AP Raw (3)–(6) allow the remaining loss $a^{-\varepsilon/4}$ after the finite period and class delay. The absolute sum uses fixed total elementary radii, the prescribed current and pair radius and fixed auxiliary budgets. The incidence forms act on the full output with both ends pulled back. Mixed contacts, equation subtractions, shared births, the unit and output arguments stay unfiltered. AP Continuation (1) requires one ordered union of observations before marking microscopic ordinary arguments. The estimate does not resolve internal contact pairings, inspect the uncut matching, cut arbitrary composite operators or permit unbounded unrestricted middle heights.

## Source pins and checks

The PositiveRadius tree `a14f7f480799c02ed0c1d32782157f4a97e6991d` agrees with input `c1a25f45a8171aa6b684b414a522be67e27e27d5`. The additional citation in `physical.md` relative to `56559ed77d1c4c6403b849f57d30bb011448bc6e` is accurate. Variation §4 lines 358–365 expressly give real spin-blind intertwining, original seam signs, rectangular composition and real wave factors.

| File | Git blob |
|---|---|
| windows.md, original | `22e5a378bb273a4b32246c15ed3aea6ef4cf750f` |
| windows.md, corrected display | `d50759d81e1ceadf62e9f26bb44b6532f5ce2037` |
| check_windows.py | `d9bae370577f8fe89a7b67e591889303d3b90148` |
| check_exact.py | `152a070abe79c3f41ff0e15cc94e265a7c20ec9b` |
| physical.md | `7d1df98a654f4af1b02285675e8f4f872ebf264f` |
| finite.md | `4800628271a2e86a377744027eb4ec6a9d252129` |
| PositiveRadius/law.md | `cba63af44c57889759489c58767c720d287b29ed` |
| PositiveRadius/ordinary.md | `f641c48ef6769d99da49649f4e51ba177ae68420` |
| PositiveRadius/heights.md | `28c19733399239d90b4fcbf0b0790c16016376e5` |
| Source | `74fb77bf805a2f4a52abec18c636b0a808baaa30` |
| AP Raw | `c4b06c6a715b7d34a1d2e6f0450c7e81190a0d10` |
| AP Radius | `4664985658aca8712cf32d9baab032935d62492a` |
| AP Continuation | `72ec66ac6a46411007cbba0bef466b6790145857` |
| Retained | `59e21bc5fe4d4585840a014a9160bcfbcc16b8d2` |
| Variation | `12bdbf486f0432f8c14c37b4f4e2107536bf0b27` |

I ran `python3 -I -B -W error check_windows.py` at both versions. All 79,053 checks passed per run. Independently I counted partial matchings by the first ordinary vertex, allowing it to remain unpaired. Weighting each unrestricted position by $z$ gives $3+4z+z^2=(1+z)(3+z)$ for an exposed ordinary edge and $1+z$ for an output edge. All 76,062 coefficients for $0\le b\le24$, $0\le q\le9$ matched (5) times these type polynomials. The nonempty cases included 42,054 short and 33,758 long remainder checks. Independent exact complex $8\times8$ symplectic block tests passed 96 equal and 96 opposite projected price checks and 36 unequal-height vanishing tests, including kernel and repeated heights. The analytic and multiscale hypotheses of the cited work remain in force.

Signed by OpenAI Codex GPT-6 `/root/single_mark_review`, AI reviewer under Li Botao, 29 December 2026 UTC.
