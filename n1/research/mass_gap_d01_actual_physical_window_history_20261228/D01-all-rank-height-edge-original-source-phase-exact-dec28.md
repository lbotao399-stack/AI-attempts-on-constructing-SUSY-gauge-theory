# Original #1268 / #1302 all-rank height-edge phase

Author /root/947_breaking_scope, Dec28. Source Words blob72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (with separately signed dagger erratum), original (2)-(3), actual CenteredEquation.annihilator and CenteredAction.remove_centered (#1268), #1302 Edges(1)-(2) blob075f21161c9518960b90aede9aac5b3ad52c527c. No asymptotic estimate or grade.

## 1. Direct original source expansion before general induction

Original left-source expression is exp(λ^T C D λ/2+η^T λ). The exact centered source is obtained by adjoining χ with exponent −χ^T C χ/2 divided by Pf(−C), then using η^T ψ with ψ=λ+χ, as in Words(2). The coefficient of η_1η_2 in the original exponential product is −ψ_1ψ_2: its direct factor η_1ψ_1η_2ψ_2 moves η_2 across one odd field. At degree four, η_1ψ_1η_2ψ_2η_3ψ_3η_4ψ_4 moves the three later η's across 1+2+3=6 odd fields, so coefficient +ψ_1ψ_2ψ_3ψ_4. These even bilinear factors commute, and all repeated source factors vanish; the factorial cancels exact permutations. This argument evaluates the actual original field/source ordering, not a changed Pfaffian convention, and is independent of rank.

At every rank the general source-order phase is P_k=(-1)^{k(k−1)/2}. For even k this agrees with i^k in Words(3). Deleting two slots gives exponent difference 2k−3 odd, so P_k/P_{k−2}=−1. k=2 phase − versus empty +, k=4 phase + versus degree2 −. Odd words vanish by exact parity.

## 2. All-rank original centered high endpoint

Let H=D†D for actual D; E_c its entire c² eigenspace, c>0. Define h_pre=c^-2 h E_c D†. Since normal D commutes H and E_cH=c² E_c, h_pre D=h E_c, including deficient-rank fields. Let z=h_pre(1−D)C. Actual centered equation annihilator gives original(centered C(hE_c) a)=−original(remove z a) for arbitrary earlier bra a. Exact CAR remove z(centered C l a)=(z·l)a−centered C l(remove z a) yields alternating deletion of each preceding row. It never divides by vacuum; kernel saturation is automatic. Positive-band representative K_c=c^-2 E_c D†(1−D); z=hK_c C. On regular stratum h_pre=hE_c D^-1 and z=hE_c K C, K=D^-1−1. On singular stratum same identity defines K on the positive height. Since C^-1=−C and A_c(l,h)=l E_c K C^-1 h^T skew, z·l=A_c(l,h).

Native original bra actions reverse field row order: last outermost operator h, then f, then R reversed. If m=|R| is even, immediate f is reverse position j=0. Each removal at j carries field-order coefficient (−1)^{j+1} A_c(l,h), because annihilator contributes initial − and moving remove past each centered factor contributes −. Source-order phase ratio P_{m+2}/P_m=−1 converts this to (−1)^j A_c(l,h). Thus immediate f contributes +A_c(f,h) times W(R). l_i is reverse position j=m+1−i, giving (−1)^{i+1} for even m, exactly Edges(2). At k=2: W(f,hE_c)=W(empty) A_c(f,h). At k=4: W(1,2,3,E_c4)=A_c(3,4) W(1,2)−A_c(2,4) W(1,3)+A_c(1,4) W(2,3), including genuine nonzero saturated words when kernel rows remain. Odd remainder zero. The native field-order contraction is NOT the source-order contraction until this conversion.

## 3. Exact direct finite verification

Checker `check_d01_original_source_height_phase.py`
Git a0bd0a2de2cf94ce0ec1833de1121846da26e680
SHA256 1ee3acd441f455c4448370d71f2ef2e30f205181c205087154caac19c9598f52
Author PASS 27 exact rational exterior checks. Uses actual positive λ^T C D λ/2 and center auxiliary −χ^T C χ/2 divided by its Pf(−C), ordered η before λχ. Calculates source coefficients from product of nilpotent even factors and direct field products separately, at k2 and4. Fixture C is paired J blocks with appropriate chirality and Pf(C)=1. D includes genuine GW quaternionic mixed pair algebra c=3/5,s=4/5, plus matched/mismatched pairs; regular and deficient-rank fixtures. Tests k4 nonzero kernel-saturated W(4,5,0,3) in singular fixture, k2 high opposite zero there, nonzero kernel-only W(4,5), and permuted rows. Tests exact last-column source signs for positive selected height, no kernel inversion. Fixtures are finite algebra, not actual SU2 sampled gauge configurations or continuum verification. The rank-independent direct moving-η proof above is the general exact source phase, not an inference from 27 checks.

Independent mathematical sign review recorded below; strict Lean all-rank edge compilation remains separate. No D01 or U1 extra grade.
Independent 944math narrow mathematical ACCEPT: exact moving-η parity and ratio−1; native reversed field deletion −z·f then source conversion − gives +A_c(f,h), reverse j parity and k4 +−+ exact. Accepts fixture scope only; checker not independently rerun by 944math. Separate checker replay is an implementation audit. General math sign accepted; formal all-rank edge pending compiler.
