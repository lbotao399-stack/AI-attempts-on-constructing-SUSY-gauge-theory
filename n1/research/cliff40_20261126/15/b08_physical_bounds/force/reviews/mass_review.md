# Distinct analytic review: complete polar source mass derivatives

27 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.
Reviewed author: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_mass`.

**Scope of this review:** analytic review of
`mass/polar_source_mass_derivatives.md`, equations (1)–(24), and its
imported complete conjugation, polar map, source ordering and canonical
normalization. This reviewer authored the separate interacting time
smoothing component in `force/`. The mass argument was independently
read and checked; this is a distinct internal same-system AI review,
not external human refereeing or proof-assistant certification.

## Conclusion

The written argument proves the stated bounded supplier: first and second
ordinary mass derivatives of the complete density-centered source map,
including the mass dependence of its polar factor, have the displayed
degree-dependent bounds independently of spatial volume. The bounded
profile-direction extension is valid. No analytic defect was identified
in equations (1)–(24).

The conclusion concerns explicit source-map factors in the physical
transfer word. The proof correctly leaves the differentiated density,
kinetic propagation, thermal normalization and complete connected
physical response unsupplied. It does not close B08, prove a physical
Ward root or award a construction point.

## Independently checked steps

1. The full conjugation matrix is exactly the previously pinned one in
   `sources/local_mass_sources.md`, equation (5). Its factors form a
   positive congruence. The inverse triangular factors have norm at most
   four from `||A_can||<=3`, yielding
   `||S^(-1/2)||<=4 sqrt(max(7+m,(1+m)^(-1)))` without estimating the
   smallest eigenvalue of the extensive Fock density.

2. The full matrix algebra action of a positive Fock density has positive
   eigenvalue ratios. The invariant linear annihilator/creator space
   therefore inherits its inverse-square-root functional calculus.
   This justifies the exact half-conjugation (5); it does not set the
   polar factor's derivative to zero. The imported polar identity
   in `sources/pairing_independent_source_bound.md`, equations (5)–(7),
   supplies the sharper undifferentiated annihilation-row estimate.

3. Both derivatives of `B_m^(-T)` have their required signs and order.
   Congruence proves `-S/(1+m)<=S'<=S/(1+m)` and
   `0<=S''<=2S/(1+m)^2`. The uniform direction commutes with `B_m`,
   while the profile-direction proof retains all noncommuting factors.

4. The resolvent integrals (9)–(12) are the complete first and second
   Fréchet derivatives. The reviewer checked the only potentially
   delicate noncommuting step (14) directly: conjugate `S'` by
   `S^(-1/2)`, insert the positive contraction `S(S+uI)^(-1)`, and use
   the norm bound of that conjugated Hermitian matrix. This gives
   `R S' R S' R <= (1+m)^(-2) R S R`, with
   `R=(S+uI)^(-1)`. No noncommuting order inequality is squared.
   Both separately positive integrals in (11) are at most
   `(1+m)^(-2) S^(-1/2)`; their difference obeys (15), without an
   unnecessary factor two.

5. For a signed profile direction of supremum norm at most one,
   the second derivative is
   `2 B_m^(-T) H^T B_m^(-T) H^T B_m^(-T)`.
   Congruence rewrites its middle matrix as the square of a Hermitian
   matrix. This proves positivity and its stated relative bound even
   when the profile direction and the spatial Wilson matrix do not
   commute. The proof controls a directional derivative; it does not
   misidentify it with a sum of the norms of individual local responses.

6. The derivative-to-value constants in (19) follow from the exact cap
   `1+m>=2591/2592`, `7+m<=18145/2592`. The product of two first-row
   bounds is bounded directly by `4*18145/2591<29`, rather than by
   the looser square of the rounded constant six. The first product
   derivative has `r` terms; the second has `r` second-mark terms and
   `r(r-1)` ordered pairs of first marks. These counts give
   `6r` and `11r+29r(r-1)`, including the cubic prices 18 and 207.

7. The entire coherent polynomial is ordered before its density-centered
   map is used. Creator order and all Grassmann permutation signs agree
   with the imported source theorem. The two ordinary derivatives of
   the coincident contact are `+B_m^(-2)` and `-2 B_m^(-3)` for a uniform
   mass direction, with the full noncommuting profile replacements
   stated correctly. Saturated source degrees remain present.

8. Section 4 correctly keeps each density sandwich and every original
   time-ordered transfer factor. Its pointwise row bounds do not turn
   a joint spacetime gauge spectator into a commuting time-slice
   multiplier. Its final physical-scope paragraphs explicitly retain
   the connected mass covariance and distinguish fixed-bare RC from
   fixed-output RC-prime. No coupling estimate is claimed.

## Verification boundary

This review inspected the analytic text and the cited local/polar source
proofs. It did not run the mass component's eventual verifier. The root
reviewer is responsible for the separately recorded frozen read-only
replay, and that replay must identify the finalized file hashes.
The analytic conclusion above is not a substitute for that receipt.

The reviewer's separate exact noncommuting transfer example in
`force/interacting_time_smoothing.md`, equations (17)–(19), confirms
the necessity of the scope boundary: even a positive relatively bounded
transfer derivative does not, by itself, give a small relative derivative
of a complete source-decorated thermal word. The mass proof makes no
such inference.

## Final verification-text addendum

The final Section 6 and its verifier/certificate scope declarations were
also inspected. The complete 4096 coherent source coefficients and
orders zero, one and two are checked over each of the two declared
finite fields; this is not represented as a rational certificate for
all of those coefficients. The ordinary full-mode intertwiner and
two-mode derivative calculations are separately rational.

The reviewer requested one scope correction, which the author applied:
the exact positive negative-control squared Hilbert–Schmidt norms
`26/625`, `12493/78125000`, and `205946/2197265625` are the values in
the complete two-mode, four-state subfixtures used by `make_pair`.
Their embeddings with identity on the other four modes multiply each
value by sixteen in the full 64-state space. The final text explicitly
states both facts. This correction does not alter equations (1)–(24),
the code, or the certificate.

The final analytically reviewed proof has 17,764 bytes and SHA256
`c720631f69393651214b40047b22d1d8cba9bc13ea55ecc84a4e5f78e1bb6c2f`.
The reviewer did not rerun the mass verifier. Root's separately recorded
frozen replay remains the verification receipt.
