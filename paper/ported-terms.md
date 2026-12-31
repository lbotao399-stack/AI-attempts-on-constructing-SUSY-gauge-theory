# Did the November theorem change?

[Original SU(5) proofs](chiral-source.md#what-the-kernels-checked) · [Adjoint replay](verification.md) · [Source edits](../formal/edits/YM/CF)

## The Wilson gap carries over

Let $T_i$ be the unitary fermion shift in direction $i$ and $H$ the
Hermitian Wilson kernel. The [November gap theorem](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L198-L202)
bounds $H^2$ in the positive semidefinite order. It uses an upper
bound $e$ for all six [commutator norms](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Basic.lean#L55)

$$
\|T_iT_j-T_jT_i\|\le e \quad(i<j)
\quad\Longrightarrow\quad
H^2\ge (1-30e)1 .
$$

The [regularity hypothesis of Step 2](../formal/overlay/Paper/Step02.lean#L21-L23)
gives $e=1/60$ and hence $H^2\ge(1/2)1$. All 295 declarations
that this step uses from the November project agree through their
dependencies, including the proof of the gap.

To reach the [actual fine lattice](regulator.md#2-which-plaquettes-enter-the-sign-function),
move one two-link hop past another. There are four swaps, each
costing at most $1/1000$ in the defining representation. Conjugating
a color matrix costs at most twice as much. Thus the [separate proof
on the closed support](../formal/overlay/Paper/Support.lean) gives

$$
e=\frac{2\cdot4}{1000}=\frac1{125},\qquad
H^2\ge\left(1-\frac{30}{125}\right)1=\frac{19}{25}1 .
$$

## The action on an auxiliary field changes

The [definition of **turnX**](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Joint.lean#L20)
takes a site transformation $t$ and a unit vector field $v$ and
returns the field with value $\operatorname{turn}(t(x),v(x))$ at
$x$. The Lean type and body of **turnX** agree in the two builds.
Follow the references in them one step further.

| Reference | November SU(5) | Adjoint SU(2) |
|---|---|---|
| [**Vect**](../formal/edits/YM/CF/Lattice/Slow.lean.json) | Five defining components | Five auxiliary components |
| [**turn**](../formal/edits/YM/CF/Matter/Rep.lean.json) | $v\mapsto gv$ | $v\mapsto 1_5v=v$ |
| [**Slow**](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Slow.lean#L88-L90) on the link $U(x,i)$ from $x$ to $x+e_i$ | $\lVert U(x,i)v(x+e_i)-v(x)\rVert<e$ | $\lVert v(x+e_i)-v(x)\rVert<e$ |

Here $e_i$ is the unit step and $e>0$ is the tolerance in **Slow**.
A constant unit field passes the adjoint test at every link. In the
original test take $v=(1,0,0,0,0)^T$ and
$U=\operatorname{diag}(-1,-1,1,1,1)$. Then $\det U=1$ and
$\|Uv-v\|=2$, so the same constant field fails for $e\le2$.

The [original pairing](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Matter/PairGauge.lean#L70-L75)
depends on $v$. Its lower right block is $-\bar v\bar v^T$.
The port removes that file and defines **pairM** in
[Pair.lean](../formal/edits/YM/CF/Matter/Pair.lean.json). In the
orthonormal symmetric square of the doublet it is the constant matrix

$$
\operatorname{pairM}(v)=
\begin{pmatrix}0&0&1\\0&-1&0\\1&0&0\end{pmatrix},\qquad
\operatorname{pairM}(v)^2=1,\qquad
\det\operatorname{pairM}(v)=1 .
$$

The [change of the occupied vector](occupied.md) uses the new
pairing. The original color argument excluding a mass cannot be
applied to it.

## What was compared?

[Compare.lean](Compare.lean) imports the adjoint proofs and reads
the original compiled objects as data. The original build runs
first in a separate directory with no port modules on its search
path. Each comparison uses the **same module and declaration name**.
Lean compares the universe parameters, types and bodies, including
private proofs. Bound variables may be renamed. The comparison ignores
binder annotations and reducibility hints. It includes the constructor
lists of inductive types, mutual inductives and recursor rules.

The [703 named results at 61d61f00e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61d61f00e452618b92078c22f66fb70c1a81fd21/paper/check_closure.py)
reach 5,740 project declarations in 427 files.
Of these, 89 files also occur in the 167-module original sample. The
columns count only declarations reached in these 89 files. The theorem count
is included in the declaration count.

| First difference | All declarations | Theorems |
|---|---:|---:|
| No declaration of that name in the original module | 34 | 25 |
| Type or universe parameters | 129 | 120 |
| Body with the same type | 57 | 29 |
| Matches directly, reaches a difference through references | 75 | 30 |
| Matches throughout the project dependencies | 1,248 | 925 |
| **Total** | **1,543** | **1,129** |

The [search](compare.py) follows references in both statements and
proofs. It counts a path leaving the sample separately. No directly
matching declaration in this run needed that category. The first row
includes definitions moved between modules, as for **pairM**.
An expression can change without changing its mathematical meaning.
The [kernel replays](verification.md) check both sets of proofs
at their own definitions. A comparison of the hypotheses with the
lattice problem is still necessary.

After [setting up the project and kernels](verification.md#reproduce-the-checks),
repeat both original replays and the comparison with

```sh
python3 -I -B paper/check_chiral_source.py "$work" "$exporter" "$checker" --compare
```
