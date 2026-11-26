

## 2026-11-27 — Issue149 / PR166: complete reference Gram and local mass response

**Human operator:** Li Botao. **Assistance:** ChatGPT, GPT-6 Astra Pro;
component authors and distinct internal AI reviewers are named below.
**Input:** PR166 scientific parent e73b5f462ca661f3fee0d7b365915e79d7c921d9;
inspected main d752d60d42443378ada25f04e6d5d80e5b13b9bc; frozen original
B08 criterion b1ad828db63243a62941cc7416fe970710ffc654.
**Bounded files:** n1/research/cliff40_20261126/15/b08_local/ plus this
strict discussion append. **Status:** B08 open; accepted Wilson40.

### New calculations

1. **Original all-link cubic identity** (/root): the complete cubic
   gauge-variation source is exactly a sum of incoming and outgoing
   covariant differences at arbitrary original compact links. All 108
   ambient coordinates, the full second difference and seam signs remain.
   The unexpanded rows have 273 monomials and coefficient price 336/beta
   per output spinor. The coincident four-direction cancellation is credited
   to the E07 inventory newly merged in PR172; this packet adds the exact
   finite-lattice all-link identity and full coefficient accounting.
2. **Complete identity-Gaussian local responses**
   (/root/b08_connected_saturation): both endpoint differences give the
   N^(-8) full cubic-pair bound, including its first two mass derivatives.
   The full four-dimensional source sum and its absolutely summed local
   first/second mass responses are bounded by 1344^2/beta^2 times
   97*2^27*3^27, 101*2^47*3^33, and 323*2^67*3^38, respectively.
   All contacts, local insertion coincidences, zero-mode mass coefficients
   and thermal images remain. Vacuum terms cancel before the absolute sums.
3. **Actual positive compact-reference Gram bound**
   (/root/b08_reference_response): the complete positive defect Gram
   numerator divided by the squared reference current Wronskian is at most
   2*10^71*(1+M)^4*exp(2M)/N^4 on the specified original |m|<=M/N domain.
   At N>=10^18*(1+M)^2*exp(M/2), with 3 dividing N, it is below 1/4.
   The first two scaled ordinary mass responses are bounded explicitly,
   and the N^4-scaled zero-mass limit is strictly positive. The full S_0
   selfcorrelation, all 36 clover-plane pairs, both centered differences,
   complete harmonic contribution and both thermal images are evaluated.
   This proves an upper bound for the positive Gram expression itself;
   it is not inferred from the preceding small signed reference defect.
4. **Actual physical first-response inequality**
   (/root/b08_determinant_signal): full canonical source kernels and all
   thermal factors admit their complete mass and coupling derivatives at
   finite regulator. A full real two-copy Gram calculation bounds the
   original normalized determinant and defect responses. All source-kernel
   derivatives remain. The common normalization and explicit bare-mass
   term cancel before estimation. There is no inverse physical transfer,
   spectral-gap hypothesis, or fixed positive excitation-energy premise.

### Checks, review and remaining supplier

The frozen certificates have 17,259, 6,401, 50,547 and 1,519 checks,
respectively: **75,726** total. Separate read-only replays match them;
the fourth replay additionally counts its certificate match. Component
reviews are respectively /root/b08_reference_response, /root,
/root/b08_connected_saturation, and /root. Reviews disclose contribution
history and are internal AI reviews, not external human refereeing or
formal proof certification. The packet records all source and frozen-file
hashes. Its final integration review is separately attributed.

The reference ratio derivatives and Gaussian local mass cumulants are
useful quantitative suppliers. They have not yet been shown to bound the
full interacting first-mark Gram after both complete coarse integrations.
The uniform interacting comparison, actual critical-mass matching,
endpoint signs, physical Ward-mass slope and trajectory-domain bounds
remain open. The prescribed bare g_N^2=K_0/log N trajectory and the
distinction between RC and fixed-output RC-prime are unchanged. The common
partition cancels from the original ratio; no new partition floor or C15
prerequisite is introduced. The new route uses local algebra and polynomial
reference summability without a Yang–Mills mass-gap assumption.

**Reproduce:** python3 -I -B n1/research/cliff40_20261126/15/b08_local/reproduce.py --check.
**Next:** bound the complete interacting positive source comparison and its
connected first marks at the original signal scale, retaining the actual
critical-mass and trajectory-domain checks. No score or criterion change.
