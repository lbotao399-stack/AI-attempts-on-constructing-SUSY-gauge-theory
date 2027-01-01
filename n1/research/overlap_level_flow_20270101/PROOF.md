# Profile positions, ordered inverses and the released field map

Write $n=2w$ and $d=2\bar w$. Thus one derivative costs two units in the Lean indices. The scalar component is separate. We consider positive field weights. A missing weight can have space zero.

## 1. A matrix on all the positions

Use the joint tests and the incoming averages $B$ of [Columns (4)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md#L444-L480). The fixed input is at one stage. For field weight $n$, subtract the fit on the list without $(n,0)$, using the columns already built through $n-1$. Denote by $D_n$ the remaining top reading and by $U_n$ the coefficients of the subtracted fit. These are the **computed** [`mainBlock` and `restBlock`](LevelFlow/Computed.lean). The [joint fit proof](../overlap_reading_fit_20270101/ReadingFit/Equation.lean) gives both spin identities under the transfer hypothesis. The input `works` means that each $D_n$ up to the eligible order is bijective. It says nothing about invertibility on several positions.

Take a finite set $I$ of positions and write $\alpha=(\alpha_p)_{p\in I}$, with $\alpha_p$ a multi-index in four dimensions. Set $\pi\alpha=\sum_p\alpha_p$ and $|\alpha|=\sum_p|\alpha_p|$. The [index set](LevelFlow/Indices.lean) consists of $i=(m,\alpha)$ with $0<m$ and $m+2|\alpha|\le d$. For a multi-index $\delta$ on the positions,

$$
 \prod_p \frac{x^{\delta_p}}{\delta_p!}
 =c(\delta)\frac{x^{\pi\delta}}{(\pi\delta)!},\qquad
 c(\delta)=\frac{(\pi\delta)!}{\prod_p\delta_p!}.
$$

This [identity for divided monomials](LevelFlow/Divided.lean) explains why identifying the profile positions does not identify the indices of the matrix. For one position $c=1$. In contrast, if each of two positions carries one derivative in the same direction then $c=2$.

For output $i=(m,\alpha)$ and input $j=(n,\gamma)$ the allowed entries have $\gamma\le\alpha$ componentwise and $m+2|\alpha-\gamma|\le n$. Write $z=\rho_{s+1}/\rho_s$. By [`pivot`, `below`, `outside`](LevelFlow/Blocks.lean) and [`row`, `six`](LevelFlow/Equation.lean), [Columns (6)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md#L605-L636) is the map

$$
 (M(z)v)_i=\sum_j z^{|\gamma|} A_{ij} v_j,\qquad
 A_{ij}=
 \begin{cases}
 D_n & i=j,\\
 c(\alpha-\gamma)(U_n)_{m,\pi(\alpha-\gamma)}
      & i\ne j\text{ allowed},\\
 0 & \text{otherwise}.
 \end{cases}
$$

The scale belongs to the incoming column. An allowed entry lowers or preserves combined order. For $i\ne j$ it **strictly lowers field weight**, since $m=n$ would force $\alpha=\gamma$. This resolves ties of combined order. Each block intertwines the two spin actions by the identities for $D_n,U_n$.

## 2. Exact inverse and cost

Divide row $i$ by $z^{|\alpha|}$ and apply $D_m^{-1}$. For $z\ne0$ this row operation is injective, and leaves a unit triangular system of priority $d-m$. The [finite recursion](LevelFlow/Pivots.lean) from [ReadingFit](../overlap_reading_fit_20270101/) therefore gives a [two-sided inverse](LevelFlow/Inversion.lean). Terms above a fixed combined order in the image determine all terms above that order in the input, by induction on the same priority. This proves the filtration for the inverse, even on an infinite-dimensional component if the pivots are bijective. Spin covariance of the inverse follows by injectivity.

Here is the extra quantitative assertion. Work with normed components and the maximum norm. For nonzero $b_n$ let $U(b,r)$ multiply coordinate $(n,\gamma)$ by $b_n r^{|\gamma|}$. Put $A=M(1)U(b,1)$. Then

$$
 M(z)U(b,z^{-1})=A,\qquad
 M(z)^{-1}=U(b,z^{-1})A^{-1}.
$$

The inverse factors act on the **left**. [`left_factor`](LevelFlow/Left.lean) uses both inverse identities. Assume the two block bounds of [`Five`](LevelFlow/Local.lean) with common $\epsilon\ge0$,

$$
 \|b_nD_n x-H_n x\|\le\epsilon\|x\|,\qquad
 \|b_n(U_n x)_k\|\le\epsilon\|x\|,
 \qquad \|x\|\le C\|H_n x\|.
$$

The second estimate is per lower entry $k$, and $C\ge0$. For finite-dimensional components and $C\epsilon\le1/2$, the first and last estimates imply bijectivity of every pivot. To bound the full inverse, put

$$
 K=\max\left(\{1\}\cup
     \left\{\sum_{j\ {\rm allowed\ at}\ i}|c(\alpha-\gamma)|:i\right\}\right).
$$

The extra 1 covers the empty list. By the [row estimate](LevelFlow/Price.lean) the full error has norm at most $K\epsilon$. Thus for $CK\epsilon\le1/2$ we get $\|A^{-1}x\|\le2C\|x\|$ by absorption, as in [`Five.inverse`](LevelFlow/Uniform.lean). If $R\ge1$, $|b_n|\le R^n$ and $|z^{-1}|\le R^2$, then

$$
 \|(M(z)^{-1}x)_{m,\alpha}\|\le R^{m+2|\alpha|}\,2C\|x\|.
$$

[`Five.cost`](LevelFlow/Scale.lean) replaces the exponent by $d$. For [Columns (1)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md#L112-L119) and (5), take $b_n=L^{n/2}$, $R=\sqrt L$ and $\epsilon=L^{-9/10}$. The error margin still has to be checked at the chosen order and number of positions. These estimates do not enter the qualitative proof of the charge test.

## 3. Ordering and units

List the stages in increasing resolution, from the reference $r$ to $q$. The [downward path](LevelFlow/Path.lean) is $P=M_r\cdots M_{q-1}$, acting first by its rightmost factor. Let $s$ be the product of the spacing ratios, physically $a_r/a_q$. The map going up, [`flowing`](LevelFlow/Seven.lean), is $s^{-4}P^{-1}$. The inverse is $s^4P$. The list can be empty. For a reference spacing $a_r\ne0$, the [reference map](LevelFlow/Reference.lean) on a starting vector $x$ gives

$$
 y=a_r^{-4}\mathcal L_{q,r}^{-1}x = a_q^{-4}P x
 \quad (a_r=s a_q).
$$

For every further common route to $t$, the equation $a_r^4\mathcal L_{t,r}y=\mathcal L_{t,q}x$ is equivalent to this formula for $y$. Concatenation and injectivity give both directions. No commutation of matrices at different levels was used.

Now take one position. [`asRows`](LevelFlow/One.lean) identifies the full menu with all the retained field and derivative indices. Use the [regular start](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L143-L190), with the occupied projection retained in the paired contraction. [`Start.unique`](LevelFlow/Initial.lean) solves (8) in the column units at $q$. The input $v_{n,\gamma}$ acts on the profile with an additional derivative $\gamma$ measured in units of $a_q$. In column units this shifts the output index by $\gamma$ and multiplies by $(a_q/\rho_q)^{|\gamma|}$, as in [`Start.insert`](LevelFlow/Expansion.lean). This convention keeps the coefficients of the fitted vector in the same units as the starting end of the route. A separate conversion of that end to $a_q$ units must also convert the matrix acting on it. See [Short distance (3) and (4)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L107-L122).

For a homogeneous input $v$ placed on the undifferentiated profile by `anchor`, only the top column is used. [`Start.pure`](LevelFlow/Pure.lean) gives $E_q\iota v=e_q(v)$ independently of the extra profile factor. The lower **outputs** of $e_q(v)$ are all retained. [`Chart.identify`](LevelFlow/Recognition.lean) now shows that a vector $y$ is the computed reference vector exactly when transporting $a_r^4 y$ up to $q$ reproduces the starting readings. This is why testing the readings suffices without knowledge of $y$ in advance.

## 4. The map in the final theorem

Use the range of the actual homogeneous projection `WeightTurn.part n` for each component. This fixes the splitting of labels. A different splitting of the filtered label space in [One renormalization, Step 2](../one_renormalization_20261230/README.md#L48-L80) would require its own identification. The calculation here acts on the exact-weight summand. For each lattice and weight it uses one chart shared by all inputs in that summand. The allowed choice of chart does not assert consistency across levels or convergence of its matrices.

The [emitted coefficient list](LevelFlow/Encode.lean) uses the ordinary ordered derivative indices `LatticeDag.FieldNodes.dirs`. The combined filtration gives degree at most $n-2|\gamma|$ in doubled units. By [Charge, Lemma 4](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md#L105-L122) the spin action must be followed through all the lower readings. Here [`Start.e_turn`](LevelFlow/Initial.lean) uses the averaged projected Wick proof of #2829. [`Chart.native`](LevelFlow/Chart.lean) then intertwines the actual quarter turns using the initial lift, the ordered path and the final lift. None of these arguments invokes the index theorem.

Subtract the emitted column from the chosen lattice map. By uniqueness the [basis comparison](LevelFlow/Target.lean) is exactly membership of this **linear** error in `NullTwist.kernelAt`. The latter is a submodule, so testing a basis gives the entire summand, including the rotated input. By invariance of that kernel, subtracting the error on the rotated input from the rotated error gives exterior vanishing of the commutator. The basis is chosen once per weight from the finite-dimensional homogeneous subspace. Only finitely many weights occur in each label. [`Supplied.equiv`](LevelFlow/Supply.lean) applies the existing by-weight theorem with cutoff after period in the eventual quantifiers. No uniform onset across all weights is required.

[`FlowData.register`](LevelRoot/Apply.lean) instantiates the test on the same `o.R0` and `D.G` as [#2823](../lattice_gap_index_root_20270101/IndexRoot/Inputs.lean). Each [final theorem](../lattice_gap_index_root_20270101/IndexRoot/Final.lean) uses the supported index divisibility proof after this registration. The physical comparison of the chosen lattice fields to the emitted coefficients remains a hypothesis. In particular, constructing a second map on unrelated data would not prove the result for the ordered witness.
