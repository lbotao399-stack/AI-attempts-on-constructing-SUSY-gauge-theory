# Actual native finite filter: uniform admitted gap, cue overlap, and dimension-free normalized fixed-source receiver on a genuine transition-angle chart

Companion exact native tank/centered-source intertwiner 2cd16796. Distinguish three quantities: cue-to-filled spectral overlap (nonzero on native admitted chart), the physically relevant filled-to-mateK transition determinant (can vanish), and normalization after original gauge/cue integration (not addressed by fixed-background ratios). No volume-uniform physical bound inferred from normalized relative vector alone.

## 1. Actual admitted cue and spectral gap

Operator/Series.Safe(A) has A selfadjoint, ||A||≤16, A²≥(1/2)I. Phase/BaseState.wiel_ok gives this for the actual wiel on a Guard U e with actual Room. Hence its positive spectral projector P has uniform single excitation gap γ=1/√2. Fock/Glacier.grow=exp(tA), decay=exp(-t A polarity(A))=exp(-t |A|), so ||decay||≤e^-γt. This is only on actual admitted guard; do not use it for arbitrary raw offcap gauge field. Later actual reference repair gives admitted endpoints under its own genuine bound.

Phase/BaseState.kappa gives Valid(P,C) for the actual pair field C and genuine ZeroF cue: C unitary skew and ||P C−C ccP||≤1/3. Fock/Switchboard.stage_gap is the exact inequality ||stage(P,C)−C||≤1/3, stage=P C ccP+(1−P)C cc(1−P). Thus stage has smallest singular value ≥2/3, and its occupied restricted block has the same floor. In an orthonormal occupied frame U_P of rank r, occupied Pfaffian amplitude |Pf(U_P† C conjugate U_P)|≥(2/3)^(r/2), and the actual filled(P,C) is nonzero. The true source chart phase is the one in Phase/BaseState.salary/afield; no change of cue or determinant orientation.

For skew-unitary C the full pairWave norm is 2^(n/4): canonical skew-unitary block pairs give tensor product (1+two-creation excitation); squared norm2 for each pair. Thus a crude actual gap relative estimate for t≥0:
    ||e^{-t tr(AP)} quant(grow(A,t))pairWave(C)−filled(P,C)|| / ||filled(P,C)||
       ≤ e^-γt · 2^(n/4) (3/2)^(r/2).
Diagonalizing A proves this: any Fock occupation distinct from full positive spectral subset loses at least γ in one-particle sum; all other selected sectors vanish under lineOp P. This is finite exact, not useful volume-uniform.

## 2. Actual relative excitation quadratic gives a stronger norm and local source

The actual Phase/BaseState.produced theorem is exact: after removing same scalar exp(t energ+fund), the filtered ket is exp(sheet) sound, with sound the unit filled P reference. In native ribbon quotient E_exc=conjugate(im P)⊕im(1−P), sheet is the true even quadratic, obtained from Ave/Silk.silt and Fock/Affine.reserve,driftB,weldB:
    reserve = stage^-1 P, driftB=−reserve C cc(1−P),
    weldB=(1−P)(C−C reserve C) cc(1−P).
Their operator norms bounded by 3/2,3/2,5/2; two-sided Kcc/Kcg/Kgg multiply the actual decay on both excitation slots (transpose/conjugation preserve norm) as seen in Tour. Thus the actual relative skew matrix K on E_exc obeys
    ||K||≤C0 e^(-2γt),
and exp(sheet) sound = exp(½ b† K b†)|0> in the relative creation basis (up to the already fixed scalar phase). Exact finite skew canonical form gives singular pairs s_i≤||K||; squared norm difference from reference vacuum is
    Π_i(1+s_i²)−1 ≤ exp(C n e^-4γt)−1.
Orthogonality of degree sectors, not a worst-case determinant lower bound. It is far better than the crude bound but still grows with n at fixed t.

If a fixed-source bra were the SAME reference sound, the body-normalized expectation has denominator1 and only finitely many excitation contractions, yielding O_k(e^-2γt) corrections on any k fixed bounded one-particle rows. The actual physically relevant bra is instead mateK, filled plus line of tickA=upperP relabeled by helix.

## 3. Actual physical transition-angle receiver

At fixed admitted U,z, take true rank r=rank P and r_+=rank tickA. If r≠r_+, the actual filled-to-mateK overlap is exactly zero by different occupations, although cue-to-filled overlap above is nonzero. If r=r_+, choose orthonormal frames U_P,W_+ of these same actual projections; M=W_+† U_P is square. The actual overlap is a unit phase times det M, zero iff M singular. Put m=σ_min M. This angle criterion is independent of dimension but may be arbitrarily small. It is the physical overlap Dirac low singular direction: on im P, the map P_+P+P_-(1−P) restricts to P_+P with singular values of M; relabeling preserves this.

If m>0, the actual plus Slater bra has an exact transition representation relative to occupied P. In the adapted P frame, creation slots are occupied holes and empty particles, so excitation vacuum |0> is sound. The plus bra expansion is the product of r one-particle rows; factoring its invertible occupied block M gives the graph rows [I, M^-1 W_+† U_Q] where U_Q spans complement. Expanding determinant minors equals the exterior exponential of opposite-type particle-hole bilinear, by the elementary wedge determinant identity. Equivalently the normalized bra <B|=<mateK|/<mateK|sound> obeys
    <B|0>=1,       <B| b_i† = Σ_j B_ij <B| b_j,
where B is skew, mixed hole-particle, and ||B||≤C/m (choose B by this relation, absorbing the antisymmetric sign convention in its definition). This is the actual transition angle, not a substitute reference bra. The actual ket from Section2 is |K>=e^{S_K}|0>, S_K=½ b†K b†.

Let <L|=<B|e^{S_K}, Z=<L|0>. Since e^{S_K} commutes with b† and b e^{S_K}=e^{S_K}(b+K b†), obtain the exact relation
    (I−B K) <L|b† = B <L|b.
If s=||B|| ||K||<1, set B'=(I−B K)^-1 B. Then Z cannot vanish: otherwise the displayed relation and CAR imply inductively that <L|b_I†|0>=0 for every creation word (apply left relation, the b on remaining creation word reduces its degree). That basis spans Fock, contradicting nonzero <B| and invertibility of e^{S_K}. In this genuine angle chart,
    ||B'|| ≤ ||B||/(1−s),
    ||B'−B|| ≤ ||B||²||K||/(1−s).

Let F be a product of k actual physical bounded linear creation/removal rows, with one-particle row norms≤1. These rows transform to relative b,b† by the actual orthogonal P decomposition (at most fixed constant norm). The exact conjugation through same e^{S_K} changes only b→b+K b† and preserves b†. The normalized functional <L|A|0>/Z is determined by CAR and above bra relation; normal-order the k rows and recursively replace left creation by B' times annihilation until acting on vacuum, giving finite Wick sum over pairings. Its contraction norm bounded by C(1+||B'||); changing B' to B and row coefficients by K gives by finite telescoping
    | <mateK| F |K> / <mateK|K> − <mateK|F|sound>/<mateK|sound> |
       ≤ C_k ||K|| (1+||B||)^{k+2} / (1−s)^{k+1}.
Here |K> is understood relative to sound in the same Fock chart and all common physical gauge/cue scalar factors cancel only at this fixed background. Bounds use fixed k, no dimension factor. It also applies to true relabeled centered historical/source rows when their fixed physical maps are the same; actual contact restoration must be done separately as in the occupied source theorem. No arbitrary high-order source norm is claimed.

The exact angle chart is a meaningful conditional normalized finite-filter comparison, including nontrivial actual gauge fields with r=r_+ and sufficient nonzero singular margin. It identifies precisely the obstructed zero/near-zero sectors. Nonzero index gives zero transition overlap even though native cue overlap is bounded below in its own filled chart; accidental zero can also occur at rank equality. At free antiperiodic physical lattice low momentum, physical overlap singular values approach zero with spacing, so a minimum-angle criterion m≫e^-2γt is not automatically satisfied for t=radiusB x~log²x while physical ultraviolet scale is exponentially small in x. One cannot extrapolate the fixed-angle ratio to all gauge fields, or normalize each signed gauge/cue contribution independently. The original mass-spurion/sector and local source estimates, actual physical low mode rearrangement, and globally normalized source/trajectory comparison remain separate substantive inputs.
