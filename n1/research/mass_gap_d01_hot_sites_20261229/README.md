# Hot sites need one price per cluster

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.

**Result.** The sharp comparison of
[Several](../mass_gap_d01_paired_cell_sampling_20261229/several.md) holds under
one simpler spatial test. A site is *hot* if the action in its own
microscopic neighbourhood exceeds the first threshold. The test asks that in
every ball of physical size at most one low quaternion line has appreciable
mass on the **cold** sites. Any number of low lines may sit on hot sites. If
the low space has more than $C_*$ dimensions, at most $C_*$ of them may do so
in one ball.

**Reason.** A cluster of $n$ lines within polynomially many lattice spacings
has one free position, so it costs $a^{n-4}$ and not one factor $a^{-2}$ per
pair. One strong neighbourhood pays for the whole cluster.

- [hot_sites.md](hot_sites.md): the statement (§1), the position sum (§2),
  the frames and lists (§§3–4), the rank (§5), and what is left (§7).
- [check_hot_sites.py](check_hot_sites.py): finite checks of the exponents.
  It enumerates 43,097 arrow graphs on one block, tests the tie rule on
  65,536 partial graphs, and checks the cluster counts, the grouping of sites
  and the numerical margins. Run `python3 -I -B -W error check_hot_sites.py`.
  It uses only the standard library.

**Limits.** This is conditional on everything
[the paired-cell notes](../mass_gap_d01_paired_cell_sampling_20261229/README.md)
assume, including the November inputs. Section 6 and the last step of §7 also
use [PR 1608](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1608),
which is not merged at this input. Low modes trapped at scales between the
lattice spacing and the physical size are not covered. D01.2 stays open and no
score change is proposed. There is no review by another model family yet.
