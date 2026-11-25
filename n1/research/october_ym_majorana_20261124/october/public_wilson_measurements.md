# Measuring separated fields with the finite Wilson law

The finite law in the public October statement uses the positive square at site $x$ in coordinate directions $i<j$. The ordered transport is
$$
U(x,i)U(x+e_i,j)U(x+e_j,i)^{-1}U(x,j)^{-1}.
$$
Summing its trace defect gives the submitted Wilson energy. Equality of the energies gives equality of the normalized Haar densities at every real stiffness. Integrating each registered word and summing it against the mesh test gives equality of the two finite smears before taking either limit. On a separated test, the quotient kernel agrees with the registered kernel everywhere the test is nonzero. Hence both give the same full mesh limit at each suitable volume and the same subsequent extracted volume limit. [Six reconstructed bridge theorems](OctoberWilsonLatticeBridge.lean) · [Public definitions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/PublicWilson.lean)

Let $C$ be the resulting Wilson family and $T$ its hierarchy on the extracted volume order $p$. For a countable list of words $v_j$ and smooth compactly supported separated tests $t_j$, there exists one strictly increasing mesh threshold $N(k)$. For every choice $M(k)\ge N(k)$ eventually, and every fixed $j$,
$$
\lim_{k\to\infty} C.\mathrm{smear}(M(k),p(k),v_j,t_j)
=\int t_j(x)\,T.\mathrm{correlation}(\mathrm{none},T.\mathrm{project}\circ v_j,x)\,d x .
$$
At volume $p(k)$ select the threshold to achieve error $1/(k+1)$ for each suitable test among the first $k+1$. Take its maximum with the preceding threshold plus one. Every fixed test is eventually suitable and its fixed-volume continuum row converges along $p$. The same hierarchy carries the published contact and common OPE statements. Two hierarchies obtained from the same family on volume orders sharing a cofinal subsequence have identical unselected kernels at every separated configuration. Equality of their limiting integrals against all separated tests and continuity give the pointwise identity. [Diagonal proof](OctoberWilsonLimitDiagonal.lean) · [Pointwise uniqueness](OctoberWilsonLimitUniqueness.lean) · [Same hierarchy for the OPE](OctoberPublicWilsonExtraction.lean)

Now prescribe separated configurations $x_j$, physical words of any finite arities, and positive radii $r_j$ and errors $\epsilon_j$. For each word choose a lattice representative $v_j$. There exist nonnegative smooth separated tests $t_j$ with integral one and support in the ball of radius $r_j$ about $x_j$, and strictly increasing volume thresholds $q(j)$, such that
$$
\forall j\quad\forall k\ge q(j)\quad\exists N\quad\forall m\ge N,\qquad
\left|C.\mathrm{smear}(m,p(k),v_j,t_j)
 - T.\mathrm{correlation}(\mathrm{none},T.\mathrm{project}\circ v_j,x_j)\right|<\epsilon_j .
$$
Smoothness at $x_j$ gives a smaller closed ball on which the oscillation is less than $\epsilon_j/2$. Its normalized smooth bump contributes at most this error. The volume row contributes less than $\epsilon_j/4$, then the finite mesh contributes less than $\epsilon_j/4$. The two cutoff thresholds may depend on the word, configuration, and accuracy. This includes configurations approaching a collision through separated points. [Normalized bump](OctoberWilsonPointTest.lean) · [Two ordered thresholds](OctoberWilsonMovingPoints.lean) · [Physical field representatives](OctoberWilsonLatticeProbes.lean)

The clean-source replay checked 15 modules. Its final comparison verified the types of the six Wilson bridge theorems against the published declarations. [Clean-source replay](public_wilson_replay.json)
