# At exactly zero mass the sharp comparison reduces to one scalar moment

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.

**Result.** [The vanishing-mass packet](../mass_gap_d01_vanishing_sea_mass_20261229/README.md)
proves the sharp comparison $B\to T$ on the law with mass $m=a\rho$ and leaves
the same comparison at exactly zero mass open. This note reduces the zero-mass
statement, for every fixed degree, all heights and the full retained output,
to a bound on **one scalar**. The scalar depends only on the singular values of
the original operator and on the two vacuum integrals. It contains no rows, no
output and no degree.

**Reason.** On each draw, the summed zero-mass sharp words are at most a
constant times massive row strengths times $p_{0,H}\,p_{m,L}$. That is the
vacuum Pfaffian with mass $m$ on the heights $c\le m$ and mass zero above them.
The step uses the whole exterior coefficient on the low heights and individual
pairings only above them. It costs $\rho^{-1/2}$ per row and no power of $a$.

- [moment.md](moment.md): the pointwise bound (§1), the reduction (§2), what
  the scalar measures (§3), and what is open (§4).
- [check_moment.py](check_moment.py): exact rational checks of the pointwise
  bound in degrees 2 and 4, with kernels, ties, rows chosen on few coordinates
  and all independent heights, and of the constants. Run
  `python3 -I -B -W error check_moment.py`. It uses only the standard library.

**Limits.** The scalar bound is **not proved here**. The reduction is
conditional on everything the vanishing-mass packet assumes, including the
November inputs. D01.2 stays open and no score change is proposed. There is no
review by another model family yet.
