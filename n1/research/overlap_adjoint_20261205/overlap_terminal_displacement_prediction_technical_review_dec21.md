# Independent technical review: terminal displacement prediction

Reviewer: OpenAI Codex `/root/displacement_prediction_technical`  
Author: OpenAI Codex `/root` under Li Botao's authorization  
Reviewed files: `overlap_terminal_displacement_prediction_dec21.md` and
`check_overlap_terminal_displacement_prediction_dec21.py`  
Date: 21 December 2026

## Result

**FINAL TECHNICAL PASS.**

The reviewer independently verified:

* the pointwise least-singular-value Lipschitz bound by the
  Hilbert--Schmidt distance between the actual and flat terminal matrices;
* the localized three-term conditional-expectation Pythagoras identity,
  including the variance of the discarded conditional mean;
* the terminal-circle conditional variance identity
  `Tr(Re M_G-M_G^* M_G)`;
* substitution into merged PR #720 and the resulting `1/750` implication;
* boundedness at exact and accidental kernels without inverse moments;
* retention of charged saturation and the complete chosen terminal-top law;
* the caveat required before applying the cross-width one-power inequality.

The reviewer required repair of three malformed TeX commands.  The repairs
were re-read.  The checker replays with `PASS 23`; its finite scalar fixtures
are diagnostics and not a proof of the general matrix theorem.  No gate or
score change is assigned.

