# C15 second connected Wick transport: explicit finite-range receiver

Sources: W1 `f01793f6d1f7635210d5a1b0de8629b5596e675c:n1/research/october_route_20261125/w1_body_soul/README.md` S.2–S.5 and its rooted coefficient definition N; N15 `17afe8b9a789252b287ff4faab11af546ad16052:n1/research/october_recovery_20261125/15_majorana_block.md` lines 20–44,132–137. This is the exact λ² coefficient of the fine scalar log, BEFORE W5 gauge averaging, not an all-order result.

For antisymmetric S=M^-1 C^-1, define L as the maximum absolute row/column sum of S, J=Σ_{ab}|Ṡ_ab|, h²≥2/g, and K=sup_i Σ_{I∋i}(1+|I|)^2 h^|I||W_I|, with Re M≥g. Let W contain even Grassmann monomials of positive degree. For any two monomials I,J (including shared indices), take separate replica lists of their variables and construct the lifted covariance
  S_s = [[S_{II}, s S_{IJ}], [s S_{JI}, S_{JJ}]], 0≤s≤1.
Its norm is ≤2||S|| via compression of [[1,s],[s,1]]⊗S. Thus the W1 Pfaffian Gram bound holds for all its minors with h per index. At s=0 the Pfaffian factors; at s=1 it is the exact original moment in concatenated order. If there is a repeated variable, the latter vanishes, just as the exterior product does. Therefore the pair cumulant equals ∫₀¹∂_s Pf S_s ds.

Differentiate in t, a single-link path. In the covariance part of ∂_t∂_s, one term differentiates the marked cross entry, yielding J K² h^-2: fix its two indices i∈I,j∈J and sum the corresponding root budgets. The remaining terms delete a second Wick edge, yielding minor bound h^(|I|+|J|−4). Split the second (differentiated) edge into three types:
1. Internal to I: fix its two indices and anchor I at one of them. Sum the ordinary cross edge over J using its endpoint root budget and the row bound L, leaving at most |I| choices; K pays this degree factor.
2. Internal to J: symmetric bound using the column sum.
3. Cross: fix both of its endpoints, anchor each monomial there. The ordinary cross edge has at most |I||J| choices of size at most L, paid by K. The replica cross scaling on the second edge is at most 1.
Each costs at most J L K² h^-4, even after dropping the restriction that the edges be disjoint. Including differentiation of both W coefficient copies, the full bound is
  |d κ₂(W,W)/dt| ≤ J K²(h^-2+3L h^-4) + 2 K L h^-2 Σ_I |I| h^|I||Ẇ_I|.
For the last term, use the same connected Pfaffian interpolation with one mark, rooted W on its endpoint, and explicitly sum |I| choices on Ẇ. This is a one-marked connected second-order bound, not a product of the already bounded first moments.

At fixed N15 L=3, b=1, |m|≤1/64, the full operator has g≥5/1728 and site ℓ¹ matrix stencil radius R=8 (the cell QᵀQ blocks are at most 8 steps across). Every scalar row/column has ≤12·17^4 potentially nonzero entries and ||M||≤10. Bound its absolute row/column sums by C0=10 sqrt(12·17^4), independent of volume. Conjugate M by exp(α dist(·,y)), with α=log(1+g/(2C0))/8. Schur test and Lipschitz distance show the conjugated M differs by at most g/2 in operator norm. The inverse has norm ≤2/g by Neumann series. Consequently each inverse entry has absolute value ≤(2/g)e^(−α dist(x,y)), and
  L ≤ (24/g) [(1+e^(−α))/(1−e^(−α))]^4.
C−1 is a signed on-site permutation, so it does not change the row/column bound. A single varying link changes D at two endpoints and can modify Q only in one 81-site cell. Hence Ṁ supported in ≤d=12(81+2) variables and rank ≤36. From Ṡ=−M^-1 ṀS, J≤L² Σ_{ab}|Ṁ_ab|≤6d L²||Ṁ||; last step uses Cauchy–Schwarz over the d² entries then √rank times operator norm. This pays a genuine local covariance transport price at order two, uniform in total box size at the stated fixed level; constants are not assumed adequate for a physical scale-uniform series or a full interacting positivity proof. An independent coefficient locality bound remains required for the Ẇ term.

Replay `python3 -I -B verify.py`: exact rational replicating Wick control, marks and overlap verification. It tests algebra and fixed inequalities, not large-volume numerical fitness.

