# Energy of measured rows at half the microscopic probe

[Finite statement](README.md) · [Contact proof](PROOF.md) · [Lean entry](SeaMeasured/Result.lean)

The following argument uses the original analytic inputs. It applies on the final constant stretch of the [increasing schedule](../overlap_adjoint_20261205/overlap_window_interval_dec28.md) under the hypotheses of [Start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md). Fix the physical period $d$, the plateau, its ratios and the observing level $s$ in the order prescribed there. All constants may depend on these data. $P_N$ denotes a polynomial bound which can change between estimates. We work with the elementary chiral rows $f=\sqrt a\,v^T$ of [Paths §1](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md) before any additional noise. The local part considered here uses fixed stencils. Retain the specified deterministic data on each path type. We prove

$$
        \int d_t\|fK_t\|^2\,d\mu\le a P_N Z_t.                     \tag{3}
$$

Write $X=x_N$ for the running parameter called $y$ in Passage, and take
$$
 \tau=\sqrt X,\quad y=a^2e^{-\tau},\quad t=y/2,\quad
 u=\lceil N^\theta\rceil,\quad R=L^{-\lceil\sqrt u\rceil}.
$$
Thus $R$ is the dimensionless radius in $z=m/a$ and $y$ is a bare mass. Eventually $t/a\le R$, $a^9\le R^5$, $a^2 e^\tau\le1$ and $a^{1-10^{-9}}\le e^{-2\tau}$ by the schedule. [Positive (1)](../overlap_adjoint_20261205/SharpResonance/positive.md) supplies (1) at $y$. Bounds on a positive pair at the assigned sea mass alone would not give (3). Even the older $P_Na^{4/5}$ bound for the pair at $t$ would lose $1/t$ on converting it to an energy.

## 1. Local terms and the first mass degree

Use the unscaled ordered word $W_m$ of [Source (1)–(5)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) with the [bra correction](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md). For the paired direction $f'=\bar f J_{\rm spin}$, put
$$
 B(z)=e^{-b_N(z)}/Z_0,\qquad
 L_f(z)=B(z)\int g\,\sigma W_{az}(f,f')\,d\mu .
$$
Here $\sigma$ is the chirality and $b_N$ is the common pure mass scalar in [Analytic §3](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md). That section gives $|B(t/a)Z_t|\ge1/2$ after delay by the empty reading. Use the same scalar to extract the marked coefficients. The signed pair satisfies $\sigma W_t(f,f')=t p_t\|fK_t\|^2$ on the gauge support. This positive orientation and the negative sign for the partner used in the field-word formula come from the different right rows.

At degree zero in $z$ the pair has charge two modulo four. On the trivial-center support we use the original index divisibility input and [charge equivariance §1](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md). In particular scalar extraction, the masks and the matching respect the character **before** evaluation, including at singular compressions. No numerical exponent with the two marked directions at mass degree zero can be produced. A single odd direction cannot be extracted as a scalar. The final empty evaluation of the mass-free pair is also zero. Retaining a zero-degree absolute scalar estimate and only then subtracting its final value would lose a power.

Take $b=a^{5/2}$ for each odd direction, $R_j=a_j/a=L^{N-j}$ on the stretch. [Local (1)](../mass_gap_d01_vanishing_sea_mass_20261229/local.md) bounds the absolute sum at radius $R$ of the positive mass degrees of a newly extracted two-label scalar by $P_N R a_j b^2 R_j^{6/5}$ per anchor. The power $6/5$ uses two odd directions. After extraction remove the scalar from further iteration. Summing the $O_d(a_j^{-4})$ anchors and the levels gives at most
$$
 P_N R a^2\sum_{j=s}^{N-1} R_j^{-9/5}\le 2P_N R a^2.
$$
Each such term multiplies the unmarked residual just once. Its absolute Taylor sum is bounded at the fixed stop by [Analytic (3)–(4)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md). There is no product of disjoint two-label scalars using these same labels. With both labels at the stop, the joint term or the two singles cost $P_N a^{19/5}$ by Local §2, already at most $P_N R a^2$. The same estimates hold at each finite Taylor order and hence for the absolute series by passage to the increasing sums of norms. The charge argument permits dropping the final constant term in that series.

After absorbing fixed evaluation constants into $P_N$, the absolute positive-degree Taylor sum of $L_f$ at radius $R$ is at most $3P_N R a^2$. On $0<t/a\le R$, take a factor $t/(aR)$ out of every summand. Thus $|L_f(t/a)|\le3P_N a t$. Division by $t|B(t/a) Z_t|$ yields (3) with coefficient $6P_N$. [Layers and stencil](SeaMeasured/Local.lean) take the absolute series, its layer bound and the residual vacuum lower bound as inputs. [Shell](SeaMeasured/Shell.lean) and [Stop](SeaMeasured/Stop.lean) prove the numerical summation with $J=L^{6/5}$. The RG estimates, index hypothesis and the identification of the series are analytic inputs. Stencils carrying only an $a^{-o(1)}$ bound need their own accounting for any polynomial conclusion.

## 2. Path rows with fixed data

At one width and one spin component write the row as $\sum_i z_i v_i$, where $z_i\ge0$ and $\sum z_i^2\le a$. Fixed phases of norm at most one are included in $v_i$. Take the actual ordered adjoint transports from the prescribed roots, with reversals and seam conventions. See [Ordinary §§1–3](../overlap_adjoint_20261205/overlap_joint_schedule_ordinary_dec26.md) and [Walk](SeaMeasured/Walk.lean). Fix the root color in each component. Split bounded multiplicities so there is at most one occurrence for a given root label and tip. One can absorb a polynomial bound for the sum of squares by rescaling. The real Gram entries are
$$
 G_{ij}=\int d_t\operatorname{Re}\langle K_t^*v_i^*,K_t^*v_j^*\rangle\,d\mu .
$$
In [Weyl](SeaMeasured/Weyl.lean) the restriction of $K_t$ between equal chiralities has the same matrix elements as $K_t^*$ there. Since $K_t+K_t^*=2tK_tK_t^*$, [ordered](SeaMeasured/Word.lean) identifies
$$
 tG_{ij}=\operatorname{Re}\int g\,\sigma W_t(v_i,v_j')\,d\mu .
$$
The identity works directly for different rows. Ordinary row paths depend only on the links. With the empty output, distinct root labels give $G_{ij}=0$ by the independent root rotations in [Vanish](SeaMeasured/Vanish.lean). This step retains every internal cancellation, even when one root is on the other path.

For equal roots, take a near pair to mean that the periodic displacement of the two tips belongs to the symmetric box of radius $b$ in lattice units. Each row has at most $(2b+1)^4$ near neighbors and at most $n^4$ entries for its root, $n=d/a$. This includes wrapping and coincidences by [Box](SeaMeasured/Box.lean). Each transported tip has norm at most one and is supported on three colors in one spin slot. Apply the fixed-coordinate mean bound to its squared energy and then the arithmetic mean to a cross term. [Coordinate](SeaMeasured/Coordinate.lean) and [Capacity](SeaMeasured/Capacity.lean) give
$$
 G_{ij}\le3\,\frac{Z_y-Z_t}{6n^4t(y-t)}
   \le 3\frac{4K}{3d^4} Z_t .
$$
This step estimates the energy itself. It needs no signed traversal estimate for the short paths.

For distant tips of the same root it suffices that $tG_{ij}\le C_N a^8 Z_t$. This is precisely [Distant](SeaMeasured/Native.lean) at the displayed budget. The absolute value of the **integral** will also satisfy the bound in §3. Since $n^4 a^8/t=2d^4a^2e^\tau\le2d^4$, the symmetric row bound and $2z_i z_j\le z_i^2+z_j^2$ give
$$
 \sum_{ij} z_i z_j G_{ij}
 \le a Z_t \left((2b+1)^4\,3\frac{4K}{3d^4}+2d^4 C_N\right).       \tag{4}
$$
See [Schur](SeaMeasured/Schur.lean), [Paths](SeaMeasured/Paths.lean) and [torus](SeaMeasured/Torus.lean). A phase chosen separately for every path after the draw can destroy the cancellation. The [finite controls](readings.py) include examples at the level of signed arrays.

## 3. A polynomial separation window

The separation $D=\lceil a^{-1/20}\rceil$ in Paths would give a power loss in the near count of (4). We record the changes needed to use instead
$$
 H=\lceil X^5\rceil,\quad D=\lceil X^7\rceil,\quad b=100D .
$$
We use only the first, many-group traversal in [Passage §§1–3](../overlap_adjoint_20261205/overlap_joint_schedule_passage_dec26.md) and its massive version in [Links §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/links.md). This change of parameters is an analytic argument based on their proofs. The cited theorems as stated use the longer window. Retain their delay, observation level, fixed number of original coordinates, representation, chart tests and first-step constraints.

1. In the first row of Passage (1) keep the bound $X^2$ for the number of additional groups. For a scale ratio below $cH$ the descendants of a parent can meet at most one additional group, exactly the separation argument of that proof. At larger ratios the additional sum is bounded by $C X^{2+\alpha}(cH)^{-\lambda}$, with $\alpha\le3$ the coordinate exponent and $\lambda\ge2$ the decay exponent in the parent count. It is bounded since $(cH)^2\ge X^5$ eventually. The cover sum and the strict hit reserve are therefore unchanged. Keep the lengths at most $X$ in ratio units for the new coordinates and zero lengths at the two original sites. See [parent_hit](SeaMeasured/Passage.lean).
2. In the derivative proof, the microscopic inverse radius $\lceil X^{1/32}\rceil$, the first-step input range and the tested chart ranges are less than $H/100$ after delay. The ordered contour errors, cross contractions of equations and discarded endpoints in Passage (5) cost $\exp(-cH+O(X^2\log X))$ up to fixed constants. The reciprocal of the sparse right side of Passage (4) costs at most $\exp(O(X^3+X^2\log X))$ since $S_N^{3/2}<X$ and the number of derivatives and events is $O(X^2)$. After this comparison a factor $\exp(-cH/2)$ remains. Thus the estimates with one discarded endpoint still fit the reserve. The terms retained in the local proof of Links §2 use only the microscopic radius, the fixed Wilson gap, and the same coordinate lengths. The extra error $O(X^{2\epsilon}m\lceil X^{1/32}\rceil)$ is negligible throughout $0\le m\le aR$. No derivative of a discontinuous multiplier is introduced.
3. The conditional one-link integrations of Passage §3 are for the original gauge density. Their tested windows, mean contractions and flag probabilities use the same constants. Use $k=\lceil400\log(1/a)/\log X\rceil$ segments, each with $O(X\log X)$ selected-bond length at fixed parameters. Allow a further $300H$ steps per segment for spacings on the lift. This fits $400H$ per segment after delay, with more than $30H$ spatial separation including the factor of four and end bonds in Passage. Since $\log(1/a)=O(X)$, $k\le X^2$ and the total length is less than $D$. The rank of the traversal is fixed. Keep the complementary data in the failure term and restore the chart probabilities before relaxing success, as in Links §3. The mean, derivative and failure prices then sum to at most $X^{-1/32}$ per segment. [Segments](SeaMeasured/Segments.lean) checks the fit and $X^{-k/32}\le a^{12}$. This leaves at least the required $a^8$ after the polynomial costs. The two sites read the unscaled word from §2, with the empty exterior reading bounded at the fixed stop.
4. For the actual shortest lifted paths of [Paths §1](../overlap_adjoint_20261205/overlap_spectrum_paths_dec25.md) use the longer path from the common root. Denote the lengths by $A\ge B$. Outside the box the tip distance exceeds $100D$, so $A>50D$. Take a point $j\in[D,2D]$ steps back from the first tip. If its distance to the point at index $n'$ of the second path is $\ell$, then $A-j\le n'+\ell$ and $100D< j+\ell+B-n'$. Hence $\ell>48D$ by [Stretch](SeaMeasured/Stretch.lean). The first tip is also separated. Monotonicity and the span restrictions give the required lifted distance and ensure the remaining product on this path contains none of the chosen bonds. The same argument covers equal lengths. There is one nontrivial adjoint traversal. The opposite orientation obeys the inverse-traversal estimate. Both original word sites and all complementary products therefore meet the restrictions in step 3.

These checks establish the stated use of the signed traversal, conditional on the underlying estimates of Passage and Links. The number of near tips is bounded by $401^4X^{28}$ by [window_power](SeaMeasured/Torus.lean). Neither a general Borel row with arbitrary dependence on the selected links nor a path with repeated use of the selected bonds is covered by this argument.

## 4. Returning to the family

At a fixed width the original cells are disjoint and the site count cancels the squared cell normalization, by Ordinary §2. The deterministic root weights have the required square sum. The fixed rays, corners, spin and color components cost only fixed factors. There are at most $1+\log(n)/\log 3$ ternary widths. Apply [combine](SeaMeasured/Widths.lean) after (4) to the widths, types and local components. In general a measurable synthesized energy with coefficient square sum bounded by $D'$ costs $D'$ times the sum of the individual energy bounds, by pointwise Cauchy. This step permits even draw-dependent coefficients on **already bounded** components. Together with (3) for local stencils it gives (2) for a fixed finite list with polynomial costs. The pointwise counting estimate in Paths (1) supplies the additional hypothesis for the unit contact. The constants can grow with $s$ and $d$. This argument covers the specified sources before any further sharp outputs, incident equations or noise contacts.
