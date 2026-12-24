# Simultaneous physical resolutions in the Legendre problem

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap B08.5, C14.2 and C18.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the terminal rows (1)](overlap_connected_frames_dec24.md)
through **a4d5a63c8e8ccfe5b1eb00108515101cb1ed1923** and the
[simultaneous contacts](axial_block_contacts.md),
blob **d97abd3a43fae742822a99c16b7a22fc9635b568**.
The latter uses the actual normalized kernels. Its noise and
microscopic contact matrices are independent of the sea mass.

Take any nonempty selection of the retained widths $h=3^k$,
$1\le k\le i$. Write $h_0$ for the smallest, and take
$e^{-B\beta}\le m\le e^{-b_0\beta}$ as in terminal rows §1.
We use all twelve slots at **every** retained site of each
selected level, with the direct sum of their counting norms.
Use $C$ also for the direct sum of their original charges.
The fine space and each retained space use their own copy
in formulas.

## 1. Compatible frames and the joint contact

Use a measurable sitewise real color frame at the largest level.
In descending the forest from there, at each child multiply
its parent's frame on the right by the actual adjoint transport
from child to parent of that step. Include skipped levels in
this rule. Write $O_h$ for these block diagonal color rotations.
All transforms are orthogonal, commute with spin and preserve
the charge. Thus a parent output on transformed inputs uses
just the $1/9$ coefficients with the original spin signs.
Indeed a child frame is precisely the parent frame times the
transport in that coefficient. This fixes all relative frames,
including on overlapping paths. The uppermost frame may be
given by paths to a common anchor. At one level the rule is
unrestricted as in terminal rows. No gauge transformation of
the probability is needed. When taking gauge-invariant words,
use covariant paths to common anchors with invariant contractions
there. Introducing the frames in the sources is generally
nonlocal in the gauge variables.

Define the full lift $L$ from the selected source columns to
the fine space by
$$
          Lw=\sum_{\substack{h\\\mathrm{selected\ levels}}}
                        h^{-1/2}Q_h^TO_h^T w_h .
$$
The operators $O_h Q_h Q_{h'}^T O_{h'}^T$ are deterministic.
For $h\ge h'$ cancel the two copies of $Q_{h'}$ by coisometry
and use the preceding step identity. For the other order take
the transpose. In particular $L^TL$ is deterministic, positive
and $\|L^TL\|\le3/(2h_0)$ by the geometric series.

Write $B$ in the following matrices for the noise covariance
with its charge and field-order sign removed. Explicitly,
for $h=3^k,h'=3^{k'}$,
$$
 \begin{aligned}
 B_{hh'}&=c_{\min(h,h')}\,3^{-|k-k'|/2}
                   O_h Q_h Q_{h'}^TO_{h'}^T,\qquad c_h=(1-h^{-1})/2,\\
 S&=B+L^TL,\\
 S_{hh'}&=\tfrac12(1+1/\min(h,h'))\,3^{-|k-k'|/2}
                   O_h Q_h Q_{h'}^TO_{h'}^T .
 \end{aligned}                                                       \tag{1}
$$
Thus $S$ includes the whole microscopic contact, with the same
relative frames as $B$. For a single width $S=s_h1$.
The letter $B$ in the mass interval denotes a fixed number
only. Both matrices in (1) commute with spin. We have
$$
 \boxed{\displaystyle
 \frac{1}{3(1+1/\sqrt3)^2}\,1\le B\le S
          \le\left(\frac{1}{3(1-1/\sqrt3)^2}+\frac{3}{2h_0}\right)1 .}
                                                                    \tag{2}
$$
To see this, first keep all intermediate levels starting at
$h_0$. Let $P$ be the step shift on this direct sum, zero at
its first output and the framed parent map divided by $\sqrt3$
from the preceding level elsewhere. Then $\|P\|\le1/\sqrt3$.
The independent first noise has scalar $c_{h_0}\in[1/3,1/2]$.
Every later birth has scalar $1/3$. If $D_{\rm n}$ is this
diagonal then
$$
                     B=(1-P)^{-1}D_{\rm n}(1-P)^{-T}.
$$
For the upper bound in (2) use the birth series **starting
at width three**, where all births have scalar $1/3$,
extending the forest through all missing lower levels.
Compression to the selected levels preserves both bounds,
and $S-B$ has the norm just established.

## 2. The true fine part on the direct sum

In the original left-source order the skew exponent matrix is
$$
       K=B C^{-1}+L^TD_m^{-1} C^{-1} L,\qquad
       K-S C^{-1}=L^T(D_m^{-1}-1)C^{-1}L .                          \tag{3}
$$
These identities use [the composed kernel](uv20_exact_blocking.md)
at the actual mass without discarding noise or a part of the
quadratic exponent. Let $T=1+(h_0m)^{-1}$. For deterministic
unit vectors $v,w$ in the direct sum,
$$
 \boxed{\begin{aligned}
       \|K\|+\|S\|&\le C T ,\\
 \mathbb E_m |v^T(K-S C^{-1})w|
   &\le C\left(h_0^{-1}+
                      \ell^{1/4}\beta^{-\epsilon/32} T^3\right) .
 \end{aligned}}                                                       \tag{4}
$$
Indeed $\|L\|\le\sqrt{3/(2h_0)}$ and
$\|D_m^{-1}\|\le1/m$. For the second line recall $G=m D_m^{-1}$.
By terminal rows (1) on each selected level and Minkowski,
$$
 \begin{aligned}
 \big\|\|G C^{-1}L w\|\big\|_{L^2(\mathbb P_m)}
 &\le C\ell^{1/4}\beta^{-\epsilon/32} T^2
        \sum_{\substack{h\\\mathrm{selected\ levels}}}
                    h^{-1/2}\|w_h\|\\
 &\le C'\ell^{1/4}\beta^{-\epsilon/32} T^2 h_0^{-1/2} .
 \end{aligned}
$$
Apply Cauchy–Schwarz on the fine space and the bound on
$\|Lv\|$. Subtraction of $L^TC^{-1}L$ costs $3/(2h_0)$.
This proves (4) even with the total variation of the singular
list in the inverse term and the subtraction kept separately.
No count of all levels occurs.

The full test here uses the original field at each level in the
specified frames. Choosing unrelated link-dependent frames at
different levels need not give deterministic off-diagonal noise.
The proof does not apply a gauge-dependent change of coordinates
after taking a gauge expectation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
