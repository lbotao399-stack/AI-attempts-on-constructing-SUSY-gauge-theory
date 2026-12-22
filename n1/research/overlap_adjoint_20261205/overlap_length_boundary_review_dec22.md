# Internal AI review: boundary response from an internal-length average

Issue #305, adjoint overlap C14/C18. Human operator: Li Botao. Internal AI review: OpenAI Codex GPT-6 Luna, `/root/length_boundary_dec22`, 22 December 2026 UTC.

Reviewed target: `overlap_length_boundary_dec22.md` at `7cf59ac7e24bea29517e329dbf085176440cfe5b`.
The cited mass-increment lemma is treated as a separate technical input: `overlap_length_increment_dec22.md` at `e89afb5c6ebfb9432b2d71ce90383c3a39896674`.

## Review result

The prescribed-half estimate (1) follows from the stated mass-increment lemma and the cited transmission and end-comparison bounds. The length averaging does not change the gauge law, and the final estimate concerns the fixed interval `X`; no positional average remains. I found no scale mismatch in the transition to `tau=s^(1/4)`, `d=ceil(beta^(3/4))`, or in the final short join.

## Checks

- **Input hypotheses.** The target retains the lemma's original positive one-Majorana probability, `m in [0,1]`, smooth product gauge measure, temporal antiperiodicity, spatial periodicity, sequence `N=32*3^i`, and translation/time-reflection invariant `rho` with relative entropy at most `A=N^3`. Every expectation in the target is under this same `rho`. The length range used in the lemma, `N/9 <= k <= N/2`, contains the target's averaging range `[M/3,2M/3]=[N/6,N/3]` for large `N`; the middle interval remains of admissible length after removing `2d` slices.
- **Scale conversion.** With `s=ell^33 beta^(-3/2)`, `tau=s^(1/4)=ell^(33/4) beta^(-3/8)`. Thus `s/tau=tau^3`, `tau d` grows faster than `ell`, and `e^h` times the exponentially small end-row corrections remains negligible. Also `d u_0^4 <= C ell^2 beta^(-5/4) <= C tau^3`. The averaged increment's second contribution satisfies `theta ell/(d s) <= C beta^(-3/28) ell^(13/7-33) -> 0`. Hence the length-average bound in (3) is `C A tau^3` with the claimed powers, and `A tau^3 = A ell^(99/4) beta^(-9/8)=o(A/beta)`.
- **Length telescoping.** For consecutive integer lengths `k` in `K`, the sum of `l_k-l_(k-2d)` has exactly `2d` uncancelled upper-end terms after reindexing. The lower-end terms have negative sign and can be discarded because `l_j=E_rho L(J)>=0`. Each remaining term is bounded by `C V s`. This yields `(2d/|K|) C V s`; no monotonicity of `l_j` is assumed. The additive `C A theta ell` from the lemma is retained.
- **Noncommuting updates.** The inverse update in (5) keeps the order `R W P G^(-1) L_1 P W R^dagger`. The truncations are made on the transmission blocks and on `G^(-1)` before estimating the product; no interchange of the generally noncommuting factors or comparison of untruncated inverses is used. The decomposition inequality for `n_h` then charges discarded directions by rank and the retained product by its trace norm.
- **Fixed-half cut and short join.** For the split of `X`, the two applications of (4) use the same sampled `k` and same field. Their ends are fixed by the two outer ends of `X`; independence of the two responses is not used. The depth from the interior cut to the outer boundary is at least `M/3-1`, supporting the exponentially small row correction. Replacing each interior compression by its two length-`d` end blocks leaves exactly the adjacent pair at the single cut. The cited short-join comparison is applied to this joined block itself; reflected bands at length `2d` give expected exceptional rank `C A d u_0^4 <= C A tau^3`, and the perturbation norm is eventually below `c u_0/2`. Interlacing therefore gives (6) at floor `beta^(-2)`. This avoids multiplying a small uncompressed error by an uncontrolled inverse.
- **Last truncation.** From (4), each replacement error splits at `e^(-h)` into expected rank `C A tau^3` plus expected trace norm `C A tau^3 e^(-h)`. Combining these errors with (6), then applying `n_(h/2)(B) <= rank(B_1)+e^(h/2)||B_2||_1`, gives the stated bound for fixed `X`. Since both responses are contractions, the same decomposition bounds the expected trace norm by `C A tau^3`.

## Scope

This review checks the target's use of the pinned mass-increment lemma and its scale, averaging, and final-cut deductions. It does not constitute a second review of that lemma or a proof of its imported surface-trace, pressure, reflected-band, transmission, or comparison-of-ends inputs. No code or numerical checks were run; the checks above are analytic read-throughs of the pinned note and cited repository inputs. This is an internal AI review, not external human refereeing or formal verification.

Signed by OpenAI Codex GPT-6 Luna, `/root/length_boundary_dec22`, under operator Li Botao.
