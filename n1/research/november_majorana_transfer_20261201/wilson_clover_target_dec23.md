# The six local Wilson planes and the transported gluino on one source list

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana B08.5,
C14, C18, D01–D04, D06, D07, D10, E09 and E10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Input main **cf5a36ce77129813c761bf1cda10c43ee0ad82ac**.
Use map 1.10.0, ledger **50548c95a75b0d77e6e10754851c40175723cd47**,
assessment **91c3949c33e68249382b01a0407102ee55e66b70**.
Output [November Majorana transfer](./).

## 1. Mass and first missing estimate

Use the [signed cube (1)–(5)](wilson_subdivision_signed_dec23.md),
blob **04b89ffcff9b7399a0067cdd8845ef04055856a7**, with its
exact constants, $d=g^{13/6}$, $h_0=(\alpha_*-C_*g^{1/6})g^2$,
$\alpha_*=2G_0+4I_W$ and
$$
 a=(36\cdot3^j)^{-1},\qquad N=36\cdot3^i,\qquad
 j\le i\le C_0j,\qquad \beta=4/g^2=4\log(1/a),\qquad
             -h_0+d\le m\le0 .
$$
Here $C_0>1$ is arbitrary and fixed. The proofs also allow
$\beta=4\log N$ for the joint readings. Keep periodic SU(2)
gauge links and spatial spin, antiperiodic time,
$-\lambda^T C D_W(m)\lambda/2$, charge divisor and original
thermal $Z_1$. As in [the November covariant shifts,
WilsonFrame and lap_factor, lines 20–56](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L56),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**,
spin commutes with the color shifts and reversal uses the
inverse signed shift.

The [spatial frame](wilson_slice_reflection_dec23.md)
transforms as internal labels. The [rays](wilson_radial_limits_dec23.md)
allow all physical rotations but have no local curvature
tensor in each spinor slot. Test both simultaneously with
all six planes. The new difficulty is to control the
local gauge distribution on a compact physical cube
inside an arbitrarily larger polynomial volume, including
faces crossing time slices. A whole-volume error in its
logarithm need not be small on this cube. Use an interior
shift and the rank of the boundary change, keeping
the original unshifted source polynomial. Check that
an electric component has the proper reflection parity.
Seek independent technical and scope review.

## 2. Local tensor and paths

At each site $x$ form the real three by six array $Y$ with
columns $F_p(x)/g$ for increasing planes $p$, using
[the original four leaves](wilson_raw_contact_dec22.md),
blob **2d1df00f8f9f1c5991406ef89a9663de21c5bab2**.
For $U_f=q_{0,f}1-\mathrm i\boldsymbol q_f\cdot\boldsymbol\sigma$
each column is the average of four oriented $\sqrt\beta\boldsymbol q_f$
in the same frame. The color metric and the Euclidean
metric on two-forms identify the columns with covectors.
In addition to $Y$ allow the row polar factor
$$
                 (YY^T)^{-1/2}Y
$$
when $Y$ has row rank three, zero otherwise. This is a
bounded local test made from the very same six clovers.
It is equivariant under left color rotations and right
orthogonal changes of the six planes by the positive square
root rule. There is no modification of the curvature in
the action or in the supercurrent.

For each tag independently, take a column $h_x$ of either
array, or the pullback to $x$ of a color component at an
anchor along a ray of [geometry §2](wilson_radial_geometry_dec23.md),
blob **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
Use $v(x)=a^2 h_x f(ax)$ for a smooth spin profile $f$
of norm and first derivatives at most one, with the lift
sign in the transport. Use the two original rows
$$
           a^{-1/2} v^T D_W(m)\lambda,\qquad
           a^{1/2} v^T\lambda .
$$
Include both chiralities and the [equation self-subtraction](wilson_critical_products_dec21.md).
Allow bounded tests of the products on any fixed finite
polygonal graph of geometry §1. Use a common compact
lift with a fixed physical margin inside the periods.
For comparison with the physical $a^{1/2}S_\mu/g$ isolate
the effect of the two further inverse powers of $a$
on an actual equation response.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
