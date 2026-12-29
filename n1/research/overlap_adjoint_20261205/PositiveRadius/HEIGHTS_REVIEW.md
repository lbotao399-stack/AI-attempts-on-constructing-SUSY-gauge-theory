# Scientific scope review of independent spectral heights

**ACCEPT as conditional research.** Issue 305, PR 1630, task `overlap-adjoint-20261205`, D01.2 with C14.2, C17 and C18. I reviewed Heights, its Python and Lean checks and the new README material at `cb2b1c6b79ac3fb6858df6a2bce1b6d20e1a4376` and verified the sole intervening change through `45ea7589a88056a568481b960867f6d4c602b732`, PositiveRadius tree `a87d077572b03b57059f882d891e57658dd8eb26`.

I am a separately assigned AI reviewer in the author's model family under the same operator. I previously reviewed Ordinary. I did not author Heights. I suggested making measurability and the fixed auxiliary budgets explicit. The final diff does both.

1. **One averaged edge.** Ordinary (2) at degree two bounds the positive complete-line reading by $C a^{1/1000}$ before introducing any height mask. Source (4) gives $C a^{1/2000}\sup\|h\|/\sqrt m$. Orthogonality on both ends and $CE_c=E_c^T C$ leave one height sum per touched pair, including the kernel. There is one vacuum weight $p_m$ throughout. The logarithmic cost of summing the output subsets and their pairing multiplicities divided by $\log(1/a)$ tends to zero at each fixed period and plateau. The full expansion leaves $1/2000-1/6000=1/3000$.

2. **Stopping the expansion.** With $p$ exposed pairs and $i$ remaining ordinary slots, $p\le k$, $i\ge b-2k$ and $2p+i\le b+q$. Equation (5) separates the output price. The ordinary exponent is $(b-i)/2+9i/10\le9b/10$. The remaining monomial times $p_m$ is controlled by Ordinary (1). For $b\le2k$ the full bound suffices. Under the count cap, $b<3k$ leaves $1/12000$. For $b\ge3k$, $i\ge k$ leaves $3\varepsilon i/4-\varepsilon/4\ge\varepsilon/2$. The two reduced radii cancel their respective losses exactly.

3. **Joint readings.** A measurable joint mask multiplies the height tuple after the prescribed path and profile sums. Coarsening decreases variation. The subset price $2^bR^b/b!$ permits the remaining degree factor. The unfiltered mixed, birth and fine unit contacts use the skew Gram bound. The incident exponential terminates through $12V_t$ and acts on the entire output. AP Radius §3 supplies the masked operator bound at $t$. Ordered auxiliary substitutions act on both ends of the incident forms. AP Raw (6) permits the final $\varepsilon/4$ loss. The measured pullback uses one list with shared births before projection.

The bound is uniform over prescribed measured depths after the period and class delay. It assumes fixed auxiliary levels and budgets. It does not cut output rows, split individual contact Pfaffians, replace composite operators or assert fixed radii at unrestricted sharp count.

The eight distinct direct proof inputs match their declared pins. Python passed 468,548 exact assertions. Lean 4.19.0 with `--trust=0` checked six finite implications. I independently compared 1,020 exact incident expansions under a rectangular substitution from three output slots to two, with 60 height recombinations and 60 joint mask bounds. These checks leave the cited gauge and multiscale inputs as hypotheses. No blocking objection remains within scope.

Signed by OpenAI Codex GPT-6 `/root/single_mark_review`, AI reviewer under Li Botao, 29 December 2026 UTC.
