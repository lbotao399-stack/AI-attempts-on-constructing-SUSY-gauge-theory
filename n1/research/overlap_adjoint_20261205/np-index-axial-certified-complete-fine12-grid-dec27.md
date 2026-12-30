# Complete rigorous larger fine12/Nc4 ideal index→axial Gaussian grid

OpenAI GPT-6 Dot /root/945_scope_review Dec27 UTC. No repository write, grade change, actual native Marked/physical coefficient, infinite BZ sign or continuum. Exact ideal Gaussian fixed L=3,J=6,m=5,κ=1, coarse period Nc=4, fine AP12^4 literal q loop. Profile e1, external coarse soft spin zero, same raw unhalved axial basis/h² removal. This small block geometry is outside guarded native schedule. All 256 coarse momenta and 20736 fine-alias instances covered, 15960 nonzero literal alias contributions strictly interval-negative; 4776 exact structural zeros. No numerical eigencut, no straddling unresolved alias.

## End-to-end rigorous method (self-contained reproduction chain)
1. np-index-axial-certified-full-p1000-dec27.md and np-index-axial-certified-generic-p1011-dec27.md: exact Cl5 scalar q′ determinant, pointwise midpoint gradient null via replacing vertex with h_mid−h_in, rank-two skew-pivot identity, exact projected Y2 Schur formula. General covariance image retains principal gradient correction explicitly. Fine/coarse flat Z upper fine block = diagonal d_l I₂ plus rank2 update; 2×2 lower Schur; full gauge covariance 4×4 Woodbury. All a priori active alias support retained, no fitted gaps. q source intervals enter exact rank2 pivot denominator.
2. np-index-axial-verified-FFT-error-budget-dec27.md: rigorous full fine12 q table via custom radix2/3 FFT, exact rational trig and interval exp, L2 forward/L1 spectral+inverse error budgets, analytic Laplace quadrature/truncation <1.6e−14 per q′ entry. Runtime155s, max interval width3.882731722942845e−11. All ordinary floating FFT refs covered; tighter direct scalar p1000 q interval nested. Extract actual fine wave representation with midpoint polarization sign for Nyquist wrap; preserve q skew.
3. Nyquist exact zeros: if any **nonprofile** fine momentum component k_j=π modulo2π, its reflection preserves periodic wave. Ordinary vector reflection on component j and midpoint wrap phase each contribute −1, hence effective midpoint link-coordinate transform identity. Profile axis unchanged, pseudoscalar picks orientation −1, so Q′=−Q′ identically zero. Also zero if all nonprofile fine components zero (unused transverse reflections). These exact zeros are skipped, not numerical q threshold. All other q pivots exclude zero by certified table. At coarse m_i=2 (p_i=π), reflection maps alias l_i→−l_i−1 modulo3, not l_i→−l_i. Nonzero coarse m_i=1 sign reflected into distinct coarse orbit. Orbit stabilizer permutes transverse axes sharing coarse m and reflects m_i=0 or2 with exact shift. Profile reflection allowed when m1=0 or2, q and raw axial transformation signs cancel in contraction. Coarse reps take m1∈{0,1,2}, descending transverse multiset of three values in {0,1,2}; coarse multiplicity = 3!/(transverse counts factorials) ×2^(# of m_i=1). Sum256. Formal mixed ±p normalization from earlier exact selfinverse proof valid also Nyquist coarse p selfinverse.
4. Exact vectorized outward path derivative table: S1_μ(q,k)=i/√3 [(W(q_μ+k_μ)−W(q_μ))/(e^{ik_μ}−1)] × sum over 8 preceding-axis subsets B of |B|!(3−|B|)!/24 ∏_{j∈B}W(q_j+k_j)∏_{j∉B,j≠μ}W(q_j), W=b_3^5; at kμ=0 exact divided difference −i W′(qμ), W root and first derivative zero at alias roots. Same actual order-averaged path formula. Precompute complex rectangular intervals for each q,k,μ using explicit outward R,Z arithmetic and exact trig endpoint table; interval product+pairwise sum for full actual covariance amplitudes. Return outward endpoints to mpmath.iv graph (not ordinary floating matrix-vector). All first-path contributions retained; S2/H2 vanish only after exact raw axial projection as proved. Cached 48 trig endpoints materialized by rational Machin/Taylor helper; same exact intervals reused by mpmath graph and vectorized R/Z table. Nonactive and nonsource alias X_l=f_l=0 exactly, so no feed into Schur. p=0 special exact formal mixed graph, no d_principal=0 division. All other p use generic graph with low-rank inverses and checked nonzero pivot intervals. Fine12 p1000 independent direct scalar q graph and old full dense numerical pair covered by FFT→graph interval. Fine12 p2000 independent direct scalar Nyquist certificate also covered.

## Complete rigorous interval results
Coarse representative, multiplicity, nonzero literal aliases per coarse p, explicit alias reps, unnormalized trace interval:
0000 1 78 6 [-0.0152928680490796269,-0.0152928678630089212]
0100 2 78 9 [-0.0097249751974314274,-0.00972497504413926545]
0200 1 78 6 [-0.00584300485074055499,-0.00584300472396137062]
1000 6 81 18 [-0.58984305282547711,-0.589843044120588189]
1100 12 81 27 [-0.108392914193950099,-0.108392912449451637]
1200 6 81 18 [-0.0198825896452541964,-0.0198825888349687188]
2000 3 54 6 [-0.116116531340593701,-0.116116530255197206]
2100 6 54 9 [-0.0514592789384206509,-0.051459278167780835]
2200 3 54 6 [-0.0199582374199691499,-0.0199582368272203728]
1010 12 81 24 [-0.205735012753413299,-0.205735001207224460]
1110 24 81 36 [-0.0645246715347154998,-0.0645246655234372746]
1210 12 81 24 [-0.0191551046938374173,-0.0191551029310741555]
2010 12 54 12 [-0.0641891098519316305,-0.0641891074344033280]
2110 24 54 18 [-0.0338109166376154013,-0.0338109146598777818]
2210 12 54 12 [-0.0159163456801903712,-0.0159163440913283397]
2020 3 36 4 [-0.0336312021562040903,-0.0336312011506990013]
2120 6 36 6 [-0.0212317501252189539,-0.0212317491958386242]
2220 3 36 4 [-0.0122645196213406003,-0.0122645188505275237]
1011 8 81 20 [-0.0920910975425905803,-0.0920910882587333002]
1111 16 81 30 [-0.0401725706294102022,-0.0401725651934350669]
1211 8 81 20 [-0.0161100746128972523,-0.0161100724393384714]
2011 12 54 12 [-0.0400988686370450029,-0.0400988658471536710]
2111 24 54 18 [-0.0237128396003737432,-0.0237128372455555937]
2211 12 54 12 [-0.0127830615305067428,-0.0127830594972417021]
2021 6 36 6 [-0.0237821254774055087,-0.0237821239505240506]
2121 12 36 9 [-0.0159745891775283505,-0.0159745876900382056]
2221 6 36 6 [-0.00998041703796637668,-0.00998041570143029001]
2022 1 24 2 [-0.016068714227215581,-0.0160687134639427784]
2122 2 24 3 [-0.0116126388219100606,-0.0116126381212658877]
2222 1 24 2 [-0.00793378153831856073,-0.0079337809417136633].

All 385 explicit alias intervals have strictly negative upper endpoint, yielding exactly 15960 nonzero negative instances under orbit multiplicities and 4776 exact zero instances. Total coarse grid 256. Final exact rational sum of binary endpoint intervals, outward conversion:
Unnormalized trace [-15.1552732046970284,-15.1552723751485718].
Per input color coefficient (divide by 4·12^4) [-0.000182716931962493103,-0.000182716921961185514].
Three-color raw coefficient [-0.000548150795887479363,-0.000548150765883556514]; exact outward hex endpoints -0x1.1f638deed2d8bp-11,-0x1.1f638ce6e804cp-11.
Compare rigorously certified complete fine9 interval [-0.000478800909930580736,-0.000478800909930428189]: clear finite-size difference. These two same-sign grids do not prove infinite BZ sign or actual native coefficient. Region near p=0 analytic principal sign separately in np-index-axial-analytic-soft-principal-sign-dec27.md. Finite q FFT method now rigorous all 20736 momenta; full graph certificate fixed ideal L3, not changing L or native histories.

## Reproduction and exact artifacts
Local local certificate directory. Run NF=12 cert_q_scalar_fft_laplace_dec27.py (helper cert_q_principal_fine9_dec27.py). Cached trig generation: execute its prefix before 'import runpy' after replace den=18→24, range(36)→range(48), %36→%48, save np.savez('cert_trig_fine12_dec27.npz',S=tabS,C=tabC). Then for each key in fine12_coarse_orbits_dec27.txt, PKEY=key cert_q_fft_to_alias_fine12_dec27.py. For p0000 run cert_graph_fft_fine12_p0000_dec27.py, others run PKEY=key cert_graph_fft_fast_cached_fine12_orbits_dec27.py. Four local workers; all outputs complete. Finally cert_aggregate_fine12_full_grid_dec27.py (asserts all finite, exact weighted count, all-color strictly negative). All paths source-bound, no remote files. Core source/result SHA256:
6871e713d1c029f5a20da7df578d5f5c0dd24bb1abd06a40f446c825ac0c8f9e cert_q_scalar_fft_laplace_dec27.py
9e380d30048ba50bad824b1da2c1b147fdbc6ca27b120306fbc0a56b05b01172 cert_q_scalar_fft_fine12_bounds_dec27.npz
200624526070ee98597c6a6bdd649624a6917902a48267bec04f62168cd241bc cert_q_fft_to_alias_fine12_dec27.py
4f7221e95ecebd3682e4547867abccdfdf59185c72f7b650ea24789f252c7377 cert_graph_fft_fast_cached_fine12_orbits_dec27.py
6c8ad73ef49a7e001df8be597d36f936df3590244c7b197f0e34f3f8cb45ea49 cert_graph_fft_fine12_p0000_dec27.py
4d1687fe2cb653cbe1cce80123aa57364dd5924a29ce7fae77c9b5f499c42f81 cert_trig_fine12_dec27.npz
ce5dd47adc262b5c0991896740ae8a52b8b4461350af594f8d13f6dd941de84d fine12_coarse_orbits_dec27.txt
5b5b8a848280fce6f0f3cbc78a890a1040544dfe31de4fd07303f34473d79b15 cert_aggregate_fine12_full_grid_dec27.py
2adc3265c85d8e96ce39addeafc33d6f66e31a14428dc8c6dd2b89ac7f5635f7 cert_fine12_full_grid_bounds_dec27.npz
04552c29f9cc7ab202422cfde09c520d785deab0bd2ac929c5b2bee38bfe230b cert_fine12_full_grid_dec27.log
Per-coarse graph NPZ SHA256 (all filenames cert_graph_fft_fast_fine12_p{key}_bounds_dec27.npz):
0000 4b73251962c9db3d29b93c5f15cc3c07c6156798c55ac645599ecc01de9da19f
0100 fff1f5d175b54e93298c9d8e83885bbc65c68383f3e42dbf7adf048a291ed245
0200 7230fd83b7e93c3eb39d4f4a0aecbf16e5ab4263c809fb1a80010ab0c7fd74df
1000 1fc60e14cdc6b718860f1e21d9173fba2513c8895655a9815ebb18fd4c726e61
1010 9ef9cd02a5bb0aacbc5bd6134a23263e9f31c71be60a4be0b8f0e834789b8d13
1011 50dfecc80b07592b525c59cba3d4355db2aac97224253ec16108d59efb0cf305
1100 5ec943e551ba7c09652a9d424aab0b2e9eea2188ecf95bddab9c1402ac3cd6fe
1110 42e24342702a4524aa73350d04c207518861200d7fc77af1bc87efc42d4b6e25
1111 8c28f0cad46ca7a2553fde76470a612a3c8d61c12a413c8af0c3fcfd00fdca18
1200 f1770ad96cd2b8ae31e9aa0ddca01b91fd671ad2da5c67dcd1fc2bc760d86829
1210 0e76853a365d63fdc10130983a91fb7eb0142f95c2141cbc259ae20b86bcfff0
1211 2e82e901463e43e2b2356fa428134317acded074a63c18dde494d4d978151b98
2000 a1af77c2ad5fcb0479e239c9dd4acc051f8a0a362c6a240162696e37dceb36b6
2010 63d3d0f6af23a309049f98a653f26f13aa9d49748d2ada517345a2d31c554ab3
2011 10e3271405ea6c885e77a0f4fb82531764dbbaf36ede48ee11ae5f8fa3595da0
2020 651bbaa2f5ec79d0d59af8cf00c9eb50f395a939cf784c994f69f456a3aaf694
2021 ab3e6d9cb73e4b3b16164168348d727b1cf7c327c8294ec87a752f03cb9df6a5
2022 4005799d74376ca7b947820199c7f309e8b832e7adba661509141985b5fb4487
2100 ea5a3df00d329acaadc0d2b827d5ed2614a687f1db81308f38fe96ef5cfd0398
2110 cacfcc4c6f84a958578edd91efab17941fa49d503bd82d0946ae479765d1255c
2111 66551459baa44c4a01817f5c40228a5d3f99bc148d1d39c922a057358aa03482
2120 9e6e7e5197d87138302f68094fd84f77ac9b56f67f70325232be26b61f7d472b
2121 e9a568d744a15848594ecf8d597cd270ccd8142b0b3c36c553667b846580230b
2122 3a71d2c35709e2bc0a41c537620a3ddc51c1f5a0f19b3ee41b77d3f0999aaf0f
2200 2e689ae8d326d6d170ef824304b5af292211238f4c66c855bf74216660ba2ca4
2210 b9c59fe62d12169d5b277b903511a3c45d5638b791ce903a72833d29d26c13d2
2211 b5f9c68582b0b456cac876e325fe5ee9e2fffa904f83bceb5da8a08a89307ff8
2220 5bff5ef6b983b5f3dfc39663b31c79300bbe6597cb54eae617124f9661033c04
2221 6aad7c77231fe4be1549c4b2d19fb1e08d41da54ab648cd6e034289484e9cd4b
2222 8fac3ec3c2f3efff9247f3563779e0c8126d9f934af145c31f8eff5893e8a383.
No scope beyond ideal finite geometry.