# Exact obstruction to global Wilson reweighting with hard admissibility

This result concerns the **actual SU(2) Wilson reference measure and the repository's hard fundamental admissibility condition**. It disproves one proposed global-density transfer route. It does not disprove existence of the continuum supersymmetric theory or of an admissible regulator's continuum limit.

## Statement with the normalization fixed

Take a four-dimensional periodic hypercubic lattice with $n\ge3$ sites in each direction, hence $n^4$ sites. Give each link normalized SU(2) Haar measure. The reference probability density is proportional to

$$
\exp\!\left[-\beta\sum_p
\left(1-\tfrac12\operatorname{tr}U(p)\right)\right],
\qquad \beta\ge0.
\tag{1}
$$

The admissible event is $\|1-U(p)\|<\varepsilon/2$ at every plaquette, with $0<\varepsilon<1/30$. Let $r$ denote the angular radius of this ball in SU(2):

$$
r=2\arcsin(\varepsilon/4),\qquad
\cos r=1-\varepsilon^2/8.
$$

Let $\Delta$ denote the following exact one-link action-cost bound, without the factor $\beta$:

$$
\begin{aligned}
\Delta
&=6(1-\cos4r)\\
&=12\varepsilon^2(1-\varepsilon^2/8)^2
 (1-\varepsilon^2/16)
<\frac1{75}.
\end{aligned}
\tag{2}
$$

Then the Wilson probability of the admissible event obeys

$$
\boxed{\displaystyle
\mu_{n,\beta}(\mathrm{adm})
\le (1+e^{-\beta\Delta})^{-\lceil n^4/7\rceil}
\le \exp\!\left[-\frac{n^4}{14}e^{-\beta\Delta}\right].}
\tag{3}
$$

Consequently, if $\beta_n\le c\log n+b$ for fixed $c\ge0$, real $b$, and $c\Delta<4$, then

$$
\mu_{n,\beta_n}(\mathrm{adm})
\le\exp\!\left[-\frac{e^{-b\Delta}}{14}
 n^{4-c\Delta}\right]\longrightarrow0.
\tag{4}
$$

For the convenient sufficient condition $\beta_n\le\log n$, (2) gives the fully numerical bound

$$
\mu_{n,\beta_n}(\mathrm{adm})
\le\exp\!\left[-\frac{n^{299/75}}{14}\right].
\tag{5}
$$

The normalization (1) is the usual $\beta=4/g^2$ normalization for SU(2). For comparison, the perturbative pure-gauge coefficient $22/3$, inserted into $1/g^2=(22/3)\log n/(8\pi^2)$, gives $\beta=11\log n/(3\pi^2)<\log n$. This is only a comparison trajectory, not an identification of the bare coupling sequence in the public Lean theorem. That theorem's public regularity clause supplies an unspecified positive slope; its source conventions must be checked before applying a specific numerical slope. The theorem (3)–(4) does not need a perturbative expansion: it states exactly which growth condition is used. A different coefficient convention must be converted to (1) before using it.

The perturbative coefficient is the pure SU(2) specialization of Gross and Wilczek's one-loop calculation: https://doi.org/10.1103/PhysRevLett.30.1343. No claim about higher-order or nonperturbative running is needed for (3)–(5).

## Proof

Use the bi-invariant angular distance on SU(2): a group element with eigenvalues $e^{i\theta},e^{-i\theta}$, $0\le\theta\le\pi$, has distance $\theta$ from the identity. Its Wilson plaquette energy is $1-\cos\theta$, and its fundamental distance from the identity in operator norm is $2\sin(\theta/2)$. Thus admissibility is precisely $\theta<r$.

### A conditional one-link estimate

Fix all links except one. It belongs to six distinct plaquettes. Let $G\subset SU(2)$ be the set of values of this link for which all six are admissible. If $G$ is empty the desired conditional probability bound is immediate. Otherwise, each one of the six plaquette conditions, by itself, is a radius-$r$ ball for the link variable: the other three links form a fixed staple, and left/right multiplication and inversion preserve the angular distance. Therefore $G$ has diameter at most $2r$.

Choose any fixed SU(2) element $V$ at angle $3r$. Left multiplication sends a link value $U$ to $VU$, preserves Haar measure, and moves it a distance exactly $3r$. Hence

$$
VG\cap G=\varnothing.
$$

Every originally admissible incident plaquette has angle less than $r$. Changing the one link by $V$ changes each of its six incident plaquettes by an element of angle $3r$, up to conjugation or inversion. The triangle inequality puts every resulting angle below $4r<\pi$. Each new plaquette energy is at most $1-\cos4r$, while each original energy is nonnegative. The increase in the sum of the six energies is therefore at most $\Delta$.

Haar invariance and positivity now give

$$
\int_{VG}e^{-\beta\,\text{incident energy}}\,dU
\ge e^{-\beta\Delta}
\int_Ge^{-\beta\,\text{incident energy}}\,dU.
$$

The two sets are disjoint subsets of the conditional integration space. Dividing by the conditional partition function proves

$$
\mu_{n,\beta}(G\mid\text{all other links})
\le\frac1{1+e^{-\beta\Delta}}.
\tag{6}
$$

### At least $\lceil n^4/7\rceil$ independent conditional links

Consider all links in one fixed lattice direction. Form a graph whose vertices are these $n^4$ links and whose edges join pairs lying in a common plaquette. A plaquette contains two such parallel links; their base sites differ by one lattice step in one of the other three directions. Thus every vertex has degree at most six. Greedily choosing a vertex and deleting it and its neighbors removes at most seven vertices per chosen link. Exhausting the graph therefore selects at least $\lceil n^4/7\rceil$ links, no two of which lie in one plaquette.

Condition on every unselected link. The action in (1) is a sum of independent one-selected-link energies plus a constant, since no plaquette involves two selected links. The conditional Haar product measure consequently factorizes. The event of admissibility is the conjunction of the good sets for all selected links and the remaining plaquettes, which depend only on the conditioned links. Apply (6) to every factor, then integrate over the conditioned links. This proves the first inequality in (3).

Finally $0<e^{-\beta\Delta}\le1$, and

$$
\log(1+x)\ge x/2\quad(0\le x\le1),
$$

because the derivative of the difference is $(1-x)/(2(1+x))\ge0$ and the difference vanishes at zero. This proves the second inequality in (3), and substitution proves (4)–(5). The factorization in (2) follows from $\cos4r=8\cos^4r-8\cos^2r+1$; all three factors after $12\varepsilon^2$ are positive and strictly less than one, so $\Delta<12\varepsilon^2<1/75$.

## Consequence for every normalized admissible density

Let $\rho_n\ge0$ be any normalized density relative to this Wilson measure, supported on the admissible event. It may contain the massless Majorana Pfaffian and gauge counterterms; no additional property of that weight is used. Hölder's inequality gives, for every $p>1$,

$$
\int\rho_n^p\,d\mu_{n,\beta_n}
\ge\mu_{n,\beta_n}(\mathrm{adm})^{1-p}.
\tag{7}
$$

In particular, under $\beta_n\le\log n$,

$$
\boxed{\displaystyle
\int\rho_n^p\,d\mu_{n,\beta_n}
\ge\exp\!\left[\frac{p-1}{14}n^{299/75}\right]
\longrightarrow\infty.}
\tag{8}
$$

Conditional Jensen's inequality also yields

$$
\int\rho_n\log\rho_n\,d\mu_{n,\beta_n}
\ge-\log\mu_{n,\beta_n}(\mathrm{adm})
\ge\frac{n^{299/75}}{14}.
\tag{9}
$$

Thus neither a global uniform $L^p$ bound nor a global uniform relative-entropy bound can justify this hard-admissibility reweighting of ordinary Wilson measure. This conclusion concerns the microscopic cutoff measures. Coarse observables or a directly constructed admissible reference theory need not have the same obstruction; their control is a different theorem.

## Exact certificate

`verify_transfer.py` checks the polynomial cost identity, the exact support correction in a finite weighted distribution, and a six-variable Pfaffian example where all vacuum density norms equal one while a normalized four-fermion coefficient diverges. These algebraic checks accompany the proof; finite examples are not used as substitutes for the all-lattice-size argument above.
