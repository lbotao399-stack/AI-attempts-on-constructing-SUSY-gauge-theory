# Volume bounds and the remaining massless moments

[Adjoint overlap #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [XuGap #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) ·
H1, U1.U05 · [Scope](task.md) · [Replay](replay.md).
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.

For the original four-antiperiodic SU(2) lattice, **all extensive
orders already obey the required bound**. This includes all fermion
words of length at least any fixed positive fraction of the volume.
It also includes the high end of the [sparse tests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/307b7e31a01fbea4962fdf8c4efca77d28a284b4/n1/research/mass_gap_u05_vacuum_disk_20261230/sparse.md)
for the ordinary powers of the Majorana bilinear.

Fix a physical period $L$, let $a$ be the spacing and write
$n=L/a$, $V=n^4$, $p=6V$. The partition $Z$ uses the physical
bare mass. We prove

$$
 \frac{|Z(1)|}{|Z(0)|} \le (C n^{18})^V
 \quad (0\le\beta\le n^2)
$$

with a constant independent of the box and coupling. In particular,
at any fixed period on the fitted trajectory and for each integer
$m>0$, eventually

$$
 |\langle Q^j\rangle_0| \le j!\, a^{-19mj}
 \qquad (V/m\le j\le p).
$$

Here $Q=\tfrac12\sum C_{ij}\psi_i\psi_j$. The analogous slot-word
bound has no factorial and even takes absolute values before the
Haar integral. See the [joint propositions](Statements.lean),
[conclusion](Result.lean) and [checks](checks.md).

## What is left

It suffices to test only paths of powers of two $d$ with
$d\to\infty$ and $d/V\to0$. On each path require a fixed integer
$b\ge0$ such that eventually
$\Re\langle Q^d\rangle_0\le d!\,a^{-bd}$.
The exponent can depend on the path. These quantifiers are
[equivalent](orders.md) to a uniform bound on all orders, to
control of all slot words, and to a zero-free vacuum disk of
fixed power radius. The path test also has an equivalent
[finite polynomial version](approximation.md) with the same link
integral and an explicit binomial depth. No separate fixed-order
hypothesis occurs.

The argument starts with an [inverse for an AP difference](flat.md),
extends the lower bound to a [box of actual links](links.md) and
[prices its Haar mass](volume.md). This also gives an unconditional
zero-free disk of radius $a^{19V+2}$. Its exponent grows with
volume. Proving the path test and bounding the signed reflection
deficit remain open. The [reflection implication](Reflection.lean)
retains both inputs. No rubric or status changes are proposed.
