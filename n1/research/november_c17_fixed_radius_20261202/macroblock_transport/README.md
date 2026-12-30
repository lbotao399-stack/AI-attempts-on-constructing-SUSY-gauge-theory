# Complete source transport at every literal ratio-three macroblock

Task: bounded supplement to #149 and #151, Wilson–Majorana C14/C15/C17. Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro, `/root/rg_supplier`. Main input: `3e6e980e15db69fdbd3c2ebe2d620229217efa3a`. Existing #138 ownership is unchanged.

The [proof](macroblock_source_transport.md) extends PR #290's two-stage comparison to every `L=3^b`, with constants independent of `b`. It retains every original source coefficient, the full Majorana contact, all intermediate gauge histories, and the original signed Pfaffian. On the explicitly measured history tube it proves

\[
\|A_H-A_D\|\le\frac{3\varepsilon}{5\sqrt L},
\qquad 0\le c_*I-c_H\le\frac{\varepsilon^2}{256}I.
\]

The exact source compensator and the normalized positive-contact interpolation are valid on every compact history, including histories outside the small tube. Only their small quantitative bounds require the tube. The interpolation changes the last pin before the original fine field is integrated; its contact remains between `I/3` and `I/2` at every depth. It is an identity for comparing the literal history, not an instruction to substitute a new regulator.

The proof gives the exact balanced-ternary mixed moment responsible for the uniform constant, explicit independent-history mismatch prices, and ordered supported jets. `verify_macroblock_source_transport.py` is a finite exact-arithmetic replay, including noncommuting rational adjoint rotations; it is not a proof of uniform gauge integration. See `verification.json` for the actual replay, and `sources.json` for immutable source pins.

The remaining physical supplier is an estimate on the original signed, gauge-integrated measure of this tube and its complement, together with the complete connected interaction norm at a common tuned trajectory. No full C14/C15/C17 completion, score increase, or Lean verification is asserted by this packet. Independent review is recorded separately by the integrating reviewer.
