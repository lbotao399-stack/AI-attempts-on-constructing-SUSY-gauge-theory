# Independent tree radius in the terminal Haar bound

For a lawful terminal representation $R$ on $V$ sites, assume $R.\mathrm{eval}\ge0$ and $R.\beta\ge0$. Let $H(x)$ be the probability Haar mass of the shell $G.\mathrm{chord}\le x$. For every independent test radius $0<r\le R.p.\mathrm{threshold}$,

$$
\int R.\mathrm{eval}(U)\,d\mathrm{prior}(U)\ \ge\
\exp\!\big[R.\mathrm{scalar}-V\{R.\mathrm{exCost}+R.\beta\,\mathrm{baseBudget}(R.\mathrm{clip},A,r)\}\big]\, H(r/4)^{3V+1}.
$$

Here $R.\mathrm{exCost}$ is evaluated at the original activity and path bounds $A,\Lambda,\delta$. The tree fixes its trunk links to the identity. Restrict its $3V+1$ free links to the shell of radius $r/4$. Their product probability is exactly $H(r/4)^{3V+1}$. Every plaquette then has chord at most $r$, so all flags vanish, the gas equals one, and `Rep.exponent_lo` gives the displayed exponential. Gauge invariance and `Tree.Forest.pack` identify the tree integral with the original integral. Positivity on its complement proves the inequality. [Lower proof](OctoberTreeHaarInputs.lean) · [Source shelter](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Vac/Shelter.lean#L101-L111)

Assume $n>1$, $0<g\le R.p.\mathrm{threshold}$ and $R.\beta g^2=1$. Write $c=\mathrm{strength}(R.\mathrm{clip})>0$ and $L(t)=\int\exp[-G.\mathrm{chord}(u)/t]\,dG.\mathrm{probHaar}(u)$. Let $F$ be complex and integrable under the product Haar prior. For $z\ge0$ take a continuous $q\ge0$ invariant under changing any of the swept links, with $z|F(U)|\le\exp[R.\mathrm{exponent}(U)+VX]q(U)$. The inequality `exponent_retains` leaves one factor $\exp[-G.\mathrm{chord}/(g/c)]$ per plaquette. Applying `weighted_elimination` to these factors gives

$$
z\left|\int F\,d\mathrm{prior}\right|
\le \exp[R.\mathrm{scalar}+V(R.\mathrm{exCost}+6+X)]\,
L(g/c)^{3V-3}\int q\,d\mathrm{prior}.
$$

The $6$ counts the unordered pairs of four lattice axes. Taking $q=1$, applying the original `HaarBudget.high` to $L$, and applying `HaarBudget.low` at $r=g$ to the denominator recovers `Rank.numerator` and `Rank.vacuum_bound`. Lean checked their full types and all explicit/implicit binder positions. [Axial factorization](OctoberAxialHaar.lean) · [Type and axiom receipt](tree_haar_inputs_replay.json)

## Optimal weak-coupling radius for the source SU(2) chord

For $r=tg$ let $B=3(R.\mathrm{clip}.\mathrm{direct}+A^2)>0$. The source gives $R.\beta\,\mathrm{baseBudget}(R.\mathrm{clip},A,tg)=Bt^2$. Dividing the two bounds leaves a factor $\exp[V(2R.\mathrm{exCost}+6+X)]\int q\,d\mathrm{prior}$ times

$$
e^{VBt^2}\frac{L(g/c)^{3V-3}}{H(tg/4)^{3V+1}},
\qquad 0<t\le R.p.\mathrm{threshold}/g.
$$

For the submitted defining representation, $H'(x)=2x^2\sqrt{1-x^2/4}/\pi$ on $0<x<2$. At fixed $t,c>0$, substitution in the two normalized Haar integrals gives

$$
\lim_{g\downarrow0}\frac{H(tg/4)}{g^3}=\frac{t^3}{96\pi},
\qquad \lim_{g\downarrow0}\frac{L(g/c)}{g^3}=\frac4{\pi c^3}.
$$

Consequently at fixed $V,B,c$ the exact coefficient left after multiplication by $g^{12}$ is

$$
\left(\frac4{\pi c^3}\right)^{3V-3}(96\pi)^{3V+1}
\frac{e^{VBt^2}}{t^{3(3V+1)}}.
$$

This limit concerns the displayed bound after extracting the original scale-dependent activity and source factor. Its logarithmic derivative in $t$ is $2VBt-3(3V+1)/t$. The unique minimizing radius of this leading profile is

$$
t_0=\sqrt{\frac{3(3V+1)}{2VB}}
=\sqrt{\frac{3V+1}{2V(R.\mathrm{clip}.\mathrm{direct}+A^2)}}.
$$

Under a cap use $\min(t_0,R.p.\mathrm{threshold}/g)$. At an inactive cap, taking the logarithm of the optimized coefficient and dividing by $V$ gives the extensive limit

$$
3\log\frac{384}{c^3}+\frac92\left[1+\log\frac{2B}{9}\right],
\qquad \lim_{V\to\infty}t_0=\sqrt{\frac{9}{2B}}.
$$

For the exact finite-$g$ optimizer write $x=tg/4$. Multiplying the logarithmic derivative of the tree factor by $t$ gives $2VBt^2-(3V+1)xH'(x)/H(x)$. The identity

$$
\frac{H(x)}{xH'(x)}=
\int_0^1 v^2\sqrt{\frac{1-x^2v^2/4}{1-x^2/4}}\,dv
$$

is strictly increasing for $0<x<2$. Its reciprocal decreases from $3$ to $0$. There is exactly one unconstrained root $t_g\in(0,8/g)$, and the exact constrained minimizer is $\min(t_g,R.p.\mathrm{threshold}/g)$. Since $t_g\le t_0$, the expansion at zero applies uniformly along these roots. Differentiating the preceding integral twice at zero yields

$$
\lim_{x\downarrow0}\frac{3-xH'(x)/H(x)}{x^2}=\frac3{20},
\qquad
\lim_{g\downarrow0}\frac{t_0-t_g}{g^2}=\frac{t_0^3}{640}.
$$

Indeed $t_g^2/t_0^2=xH'(x)/(3H(x))$ and $x^2/g^2=t_g^2/16$. Positivity of $H(tg/4)$ makes the division legitimate for every admissible radius. These optimizations use the pure Wilson terminal partition. [Haar chord density](su2_haar_chord_scope_review.md) · [Original terminal law](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/RANK/Determinant.lean#L187-L219)
