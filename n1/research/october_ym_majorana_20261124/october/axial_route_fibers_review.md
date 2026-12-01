# Independent review of the October axial route endpoints

Issue 85, pure Yang–Mills, project input `0f9f42203fc029e5225f5eb7724cb15e320a0cb6`. Codex AI review for Li Botao. I checked the endpoint formula for repeated axes, the terminal link for unrestricted targets, and the recovery of October's slab identity. [October source](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464) · [Recovery](OctoberAxialRouteFibers.lean)

**Endpoint.** An occurrence of axis $i$ in the list $l$ advances coordinate $i$ by $y_i-x_i$. All occurrences use the same two arguments $x,y$ of `axisRoute`, including when the actual walk starts at $z$. Thus
$$
 \operatorname{stop}(z,\operatorname{axisRoute}(x,y,l))_i
 =z_i+\operatorname{count}(i,l)(y_i-x_i).
$$
Here the count is the multiplicity in the list. When the start is the defining root $p$ and the target is $x$, the route reaches $x$ exactly when $x_i=p_i$ on every axis of multiplicity different from one. With no repeats this reduces to equality outside the listed axes. [October's straight legs](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Box.lean#L33-L77)

**Terminal link.** Append a fresh axis $j$ to $l$. Write $d=x_j-p_j$ and let $q$ be the resulting endpoint. Changing the target to $x+\mathrm{step}\,j$ preserves the prefix word and takes its final leg from $d$ to $d+1$. For $d\ge0$ this appends $U(q,j)$ on the right. For $d<0$ the original path ends with the inverse read $U(q,j)^{-1}$ after the path for $d+1$, including at $d=-1$. Right multiplication by $U(q,j)$ cancels this factor. In both cases the new endpoint is $q+\mathrm{step}\,j$. [Signed-leg recurrence](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Foliation.lean#L86-L106)

If $F(x)$ denotes this traveller, a vertex gauge transformation $t$ sends it to $t(p)F(x)t(q)^{-1}$. In the product with the transformed terminal link, the factors at $q$ cancel and the right factor is $t(q+\mathrm{step}\,j)^{-1}$. The actual framed link at $x$ is
$$
 F(x)U(x,j)F(x+\mathrm{step}\,j)^{-1}
 =F(x)U(x,j)U(q,j)^{-1}F(x)^{-1}.
$$
Under the hypotheses of October's `vertical`, the full list is simple and both sites have the same pinned coordinates outside it. Hence $q=x$ and the right side equals one. The proof uses no condition that the neighboring site stays inside the box. [Gauge action](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Path.lean#L129-L144) · [Original vertical identity](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Pick.lean#L21-L41)

**Noncommuting test.** Use the unit quaternions $I,J,K$ in $SU(2)$, with $IJ=K$, $JI=-K$, $I^2=J^2=K^2=-1$. Take $p=0$, $l=[0,0]$, final axis 1, and $x=(1,d,0,0)$. The endpoint is $q=(2,d,0,0)$. Put $I$ on the axis-0 link from $p$, put $J$ on all axis-1 links based at $(2,t,0,0)$, and put $K$ on all axis-1 links based at $(1,t,0,0)$ for integer $t$. Assign one everywhere else. Direct multiplication gives $F(x)=IJ^d$.

| $d$ | $F(x)$ | $F(x+\mathrm{step}\,1)$ | $F(x)U(q,1)$ | $F(x)U(x,1)$ |
|---:|:---:|:---:|:---:|:---:|
| $-1$ | $-K$ | $I$ | $(-K)J=I$ | $(-K)K=1$ |
| $0$ | $I$ | $K$ | $IJ=K$ | $IK=-J$ |
| $1$ | $K$ | $-I$ | $KJ=-I$ | $KK=-1$ |

At $d=0$ reversing the correct factors gives $JI=-K$. The freshness condition on the final axis is essential too. For $l=[j]$, $p=x=0$, and constant $j$-links $I$, the full list $[j,j]$ gives $F(0)=1$ and $F(\mathrm{step}\,j)=I^2=-1$, while $F(0)U(0,j)=I$.

I independently enumerated 21,600 signed quaternion cases across all four choices of final axis, prefixes of lengths zero through three with repetitions, and final signed lengths $-2,-1,0,1,2$. Direct step-by-step products checked the counted endpoint, its successor, and the transformed recurrence. I independently ran Lean 4.32.0 on the recovery source with SHA-256 `12c440eb90926c513e6cd9e213a9e446a34eb2c71bde7059a4f0628c0ca6dab0`. The three printed axiom sets for `counted_route_end`, `traveller_successor`, and `recovered_vertical` each contained `propext`, `Classical.choice`, and `Quot.sound`. This recovers the stated cover-path identities. The interacting fermion estimate for Wilson–Majorana B08 remains open.
