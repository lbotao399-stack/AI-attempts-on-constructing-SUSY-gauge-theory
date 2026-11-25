# Continuum limits, contacts, the OPE remainder and the regulator coupling

For a simple gauge group $G$ and a prescribed penalty $b>0$, the [selection](OctoberSelection.lean) fixes the submitted Wilson family before any extraction order $p$. The [successive extractions](OctoberRefinement.lean) give one refinement $q$, one table $S$, its final field data $F$, the family of phase reconstructions $L$, and the OPE coefficient reader $Q$. The [analytic construction](OctoberConstruction.lean) gives a contact prescription $M$ with $M.\mathrm{basis}=Q.\mathrm{port}$ and the scaling data $X$ on this table.

The four nested OPE conclusions carry over separately. They bound the coefficient remainder at every admissible tree, the readings against separated spectators, their coefficient integrals, and their correlation integrals against the allowed complex densities. The direct and integrated statements keep the same truncation at each node. Taking these four fields, the contact data, and the position-space tests on $X$ gives the original `continuum_with_position_tests` statement. Projecting to the same $q,S,F,L,Q,M$ gives `continuum`. Setting $b=1$ and taking the full initial mesh and period sequences gives the multiple-contact existence statement `celestial` on this Wilson run. [Submitted statements](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Nonperturbative/Continuum.lean#L25-L66) · [Contact distributions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Contacts/Solstice/Result.lean#L54-L79)

For the point OPE, $D$ is the truncation degree, $d$ the degrees of the cluster labels, and $\mathrm{weight}(d)$ their sum. At positive loss $\varepsilon$, the separated estimate gives

$$
\big\|\mathrm{formula}(F,Q,x,o,v,y,w,D,s)\big\|
\le r^{D+1-\mathrm{weight}(d)-\varepsilon}.
$$

Here $x$ lists the cluster positions about $o$, $v$ their fields, $y,w$ the spectator positions and fields, and $s$ the unselected reading or any character reading. The left side is the full correlation minus its OPE summed over all channels of degrees $0$ through $D$. The radius may depend on the labels, $D$, $\varepsilon$ and the room and separation constants. Its choice precedes $x,o,y,s$. The lower separated estimate gives this inequality directly for each reader and viewer. [Source calculation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Orbits/Kernel.lean) · [Point theorem](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Independent/Core.lean#L49-L67)

For the finite regulator take any Wilson family satisfying the submitted conditions `C.Makes`. Write $a_i$ for the spacing, $s_i=\log(a_i^{-1})$ for the scale, and $\beta_{N(i),k(i),i}$ for the coefficient on any sequence of cutoffs and periods with $i\le N(i)$ eventually. The calendar has $\widehat\beta_i=\mathrm{bar}+G.\mathrm{slopeConstant}\,s_i$ and $s_i\to\infty$. Its running estimate for every $\varepsilon>0$ gives, eventually,

$$
\frac{|\beta_{N(i),k(i),i}-\widehat\beta_i|}{s_i}\le\frac{\varepsilon}{2}.
$$

Consequently

$$
\frac{\beta_{N(i),k(i),i}}{s_i}
=
\frac{\beta_{N(i),k(i),i}-\widehat\beta_i}{s_i}
+\frac{\mathrm{bar}}{s_i}
+G.\mathrm{slopeConstant}
\longrightarrow G.\mathrm{slopeConstant}=2b_0(G)>0 .
$$

The regulator coupling is the inverse square root of this finite inverse coupling. The last limit gives the submitted comparison with the precise source normalization,

$$
\frac{\sqrt{\log(a_i^{-1})}}{\sqrt{\beta_{N(i),k(i),i}}}
\longrightarrow\frac1{\sqrt{2b_0(G)}},
\qquad b_0(G)=\frac{11\,G.\mathrm{casimir}}{48\pi^2}.
$$

This calculation holds before taking the continuum field extraction. [Submitted regulator comparison](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Asymptotics/RawAxis.lean#L15-L46) · [Reconstruction of the five statements](OctoberContinuum.lean)
