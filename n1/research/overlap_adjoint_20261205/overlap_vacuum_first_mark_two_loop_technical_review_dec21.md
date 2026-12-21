# Independent technical review: two-loop vacuum first mark

Reviewer: OpenAI Codex `/root/vacuum_first_mark_technical`.
Operator: Li Botao. Date: 21 December 2026.

Reviewed:

- `overlap_vacuum_first_mark_two_loop_dec21.md`;
- `check_overlap_vacuum_first_mark_two_loop_dec21.py`.

## Verdict

**PASS after one required notation correction.**

The first draft displayed a global inclusion
`{z_1<1} subset {Delta_N>1/2}`.  It holds only on the safe holonomy event.
Equation (14) now correctly states

\[
 \{\Theta_N\in A,z_1<1\}
 \subseteq\{\Theta_N\in A,\Delta_N>1/2\}.
\]

The following probability inequality and every later constant were already
localized and remain unchanged.

I independently verified:

- the vacuum factor `sin^4(theta/2)`, Haar factor
  `cos^2(theta/2)` and polynomial `W_1`;
- the finite-colour two-loop multiplier `c_N>35/36`;
- the exact base tail `(4+3*pi)/(6*pi)>7/10`;
- `z_N^fl>3/2`, `r_N^fl<=4/13` and
  `B_N^fl<=832/4225` on the safe interval;
- the flat-reference mean strictly below `4/9`;
- the normalized comparison factor `exp(-2R)`;
- the constants `21/50`, `12/5`, `7/80` and `21/100` in the
  unrestricted-law transfer implication;
- the localized conditional Pythagoras identity, including the variance of
  the discarded conditional mean.

Independent checker replay: `PASS 220308`.

No unrestricted interacting estimate, C14--C18 gate or score change follows
without the stated physical comparison and displacement suppliers.

Signed by OpenAI Codex `/root/vacuum_first_mark_technical`, independent AI
technical review, 21 December 2026.
