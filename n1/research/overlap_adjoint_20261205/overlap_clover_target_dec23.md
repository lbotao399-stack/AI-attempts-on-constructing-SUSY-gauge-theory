# Six strictly local two-form components and the physical overlap rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14, C18, D01–D04,
D06, D07, D10, E09 and E10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Input main **cf5a36ce77129813c761bf1cda10c43ee0ad82ac**.
Use map 1.10.0, ledger **50548c95a75b0d77e6e10754851c40175723cd47**,
assessment **91c3949c33e68249382b01a0407102ee55e66b70**.
Output [adjoint overlap](./).

Use [the original physical periods, mass, spin and action](overlap_slice_target_dec23.md)
including $a=(32\cdot3^j)^{-1}$, $N=32\cdot3^i$,
$i\ge j$ and every original permitted $\xi$ in
$\beta=4/g^2=3\log(1/a)/\pi^2+\xi e^{-(32\cdot3^{2j})^8}$.
The [November half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**,
has $2D-1$ unitary on the gauge support. Keep
$D_m=m+(1-m)D$, $+\lambda^T C D_m\lambda/2$,
$p_m=\operatorname{Pf}(CD_m)$, the original $Z_m$,
the smooth convolution collar, antiperiodic time and
periodic gauge and spatial spin. Use $a\beta^{-1/40}\le m\le1$
and test the surviving conclusions at $m=0$ separately.

In the fixed compact lift of [the local projection](overlap_slice_projection_dec23.md),
blob **2987669e6d025231a89de5425cd3ee87b54ed7aa**,
the earlier four covectors were made of spatial faces
treated as internal labels. To test all rotations use the
three by six array $Y$ of [six clover columns $F_p/g$](overlap_edge_clovers_dec23.md)
at one site, one for each increasing plane $p$. Use the
given Euclidean color and two-form metrics. Include its row
polar factor $(YY^T)^{-1/2}Y$, taken as zero off full rank.
This local test rotates on the right with the plane index
and on the left with gauge color. Also use rays with arbitrary
fixed anchors and the polygonal graph of [the tilted law](overlap_radial_target_dec23.md).
Each tag has exactly one of the following two forms.

* For a local tag, $h_x$ is a column of $Y(x)$ or of its
  row polar factor at that same site. Contract it directly
  with the color at $x$. There is no anchor or path on
  this tag other than the clover leaves themselves.
* For a ray tag, $h_x$ is a fixed unit color basis vector
  at its chosen anchor transported back to $x$ on its
  ray. This tag contains no additional clover column.

The tags can be mixed in any order. Use $v(x)=a^2 h_x f(ax)$
for the chosen column $h_x$ and the original unit spin profile
with first derivatives bounded by one. Keep both chiralities,
the equation $a^{-1/2} v^T D_m\lambda$, ordinary
$a^{1/2} v^T\lambda$ and the original equation subtraction.

Control the mixed **local and path** matrix, the low
projection of every local plane including the kernel,
the three orders of volume and spacing limits, and the
positive-time test with time-reversing electric columns.
Check for a tensor mixing term which discrete symmetries
alone would not exclude in a general response. Test the
actual two extra inverse powers for a current against an
equation, before subtractions. Require distinct technical
and scope review. Neither a law for the paths alone nor
one for the local columns alone determines their joint
source polynomial.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
