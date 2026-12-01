# Scope review of the gap at fixed outgoing temporal holonomies

Independent review calculation by OpenAI Codex for Li Botao, issue 27, against commit `145bb671ee9cf61568a4d5d283f6b676827a3a35`. The observation fixes all rooted fundamental temporal products of the final field at fixed original fine connection $U$. The conditional $I/3200$ floor holds throughout $-1/2592\le m\le0$ in the stated side and stiffness ranges. [Claim and period certificates](observed_cell_gap.md)

**Cell resampling.** Condition on the independent random numbers used outside the first-step cell and on the independent second-step tag uniforms. The cell Gram is a function only of the internal first-step bond noises and tag uniforms, and of the first-step uniforms at its $3^4$ sites. At fixed $U$ the prior on those free variables remains their product law. Conditioning instead on the realized boundary links or realized second-step tags would change that law. A changed first-step link can touch the outside of the cell, but it has an endpoint in the cell. The second-step axial routes between patch sites stay in their coordinate box. The face test sums only internal faces. On the minimizing branch, agreement on those links gives the same score on all frames and the same unique minimizer. A temporal connector reads three edges at one transverse offset. Every changed cycle must therefore have a transverse root at coordinate distance at most $3(J+3)+1$ from the center in each direction. An interval of $6J+21$ consecutive integers has exactly $2J+7$ representatives of each residue class modulo three. Wrapping can only reduce their number. Thus $h=\min(n,2J+7)^3$ bounds the affected cycles, including when the patch wraps. [Patch score, face test and frames](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L94-L172) · [Two endpoint frames and connector](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L30-L45)

For fixed uniforms the independent second-step noises on each cycle integrate to its translated convolution density. Its positive minimum and bounded continuous dependence on the prescribed products give an everywhere-defined posterior. On the resampled variables alone the likelihood $W$ is between $a>0$ and $b$ with $b/a\le r^h$, where $r$ is the maximum convolution density divided by its minimum. For a unit-vector Gram test $0\le F\le1$ and $v=\mathbb E W$, positivity gives $\mathbb E(WF)/v\ge(a/b)\mathbb E F$. Also
$$
 \left|\mathbb E(WF)/v-\mathbb EF\right|
 \le \frac{(v-a)(b-v)}{v(b-a)}
 \le\frac{\sqrt b-\sqrt a}{\sqrt b+\sqrt a}
 \qquad (a<b).
$$
The first numerator bound follows by linear interpolation of $(W-v)_+$ at $a,b$. The prior $\mathbb EF$ is independent of the frozen uniforms. Integrating with their posterior gives both cell comparisons. No factor counts temporal links separately along one cycle.

**Constants.** Replaying the eight period tests gave the following ceiling values of $10^6(2hD_n)$ in the stiffness order $91/25,4,8,16$: $(6451,5372,6238,6441)$ for $J=4$ and $(4819,5160,6971,6890)$ for unrestricted $J$. All are below $7000$. Multiplying the per-site shell matrix and its adjoint in the shell-size inner product gives the same five potentials independently. At retention $993/1000$ and the bottom mass, the fine margin after subtracting $1/3200$, rounded down in trillionths, is $186640$. At $z_2=0$ the cycle densities equal one identically. [Cycle and Neumann arithmetic](check_observed_cell_gap.py)

**The local $1/72$ test.** Before the fine Schur substitution, dropping the Gram leaves the fine covariant variance with coefficient $1+(49/2)m>0$ and the completed mass square. Hence the lower bound $3m/(1+m)\ge-3/2591$ holds separately on each Neumann nine-cell. With retained weights $7/8$ for the central-plaquette floor and $9/10$ for the folded small-curvature floor, the two strict margins over $1/72$ are
$$
 \frac78\frac{33}{2048}-\frac18\frac3{2591}-\frac1{72}
   =\frac{25025}{382058496},
 \qquad
 \frac9{10}\frac{193}{12288}-\frac1{10}\frac3{2591}-\frac1{72}
   =\frac{125189}{955146240}.
$$
For $z_1\ge91/25$, the table gives sufficient side thresholds for these two tests. Each pair lists the thresholds for $J=4$ and for all allowed $J$. Substitution of the four one-link ratio bounds in the period certificate gives $2hD_n\le1/8$ or $2hD_n\le1/10$, respectively. For unrestricted $J$, $((n+1)/n)^3(I_2/I_1)<1$ at each tabulated threshold, so the estimate persists on all larger sides. [Neumann variance and geometry](neumann_gap_patch.md) · [Character tail](terminal_cycle_sources.md)

| Upper $z_2$ | Central plaquettes | Folded small curvature |
|---:|---:|---:|
| $91/25$ | $27,32$ | $28,32$ |
| $4$ | $30,36$ | $30,37$ |
| $8$ | $62,89$ | $64,91$ |
| $16$ | $128,210$ | $130,212$ |

On a mixed field, intermediate vectors supported on good cells form a subspace on which the direct-sum lower bound exceeds $1/72$. Its codimension gives the asserted eigenvalue count. All estimates condition one positive two-step gauge law at fixed input. The signed Ward numerator requires its original two fermionic histories.
