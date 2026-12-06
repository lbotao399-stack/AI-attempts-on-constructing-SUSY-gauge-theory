# ANOVA-damped nonabelian Fourier transport with the true likelihood

Scope: a product reference on the retained temporal links conditional on the actual fixed exterior. The physical law on these links is an arbitrary absolutely continuous perturbation, not assumed a product and not assumed to have bounded likelihood. This is a conditional Fourier transport inequality; a physical bound on the ANOVA tail for the full marked law is separate.

Let P_i be integration over one retained link under p_i, Q_i=1−P_i, and H_k the orthogonal projection onto tensors with at most k centered coordinates. Let h≥0 be the square root of the normalized true/reference density and τ_k=||(1−H_k)h||². For a unitary irreducible representation ρ let q_i=||∫ρ(g)p_i(dg)|| and A=∑_i(1−q_i²). Then
\[
 \big\|\mathbb E_p[h^2\,\rho(g_1\cdots g_n)]\big\|
 \le \min\{1,\;4^k e^{-3A/128}+2\sqrt{\tau_k}+\tau_k\}.
\]
No simultaneous diagonalization, centrality, strictly positive h, neglect of contacts or replacement of the physical law is needed for this inequality.

Proof. Work on L²(p;Vρ). Write D_i=P_i+Q_i/2 and let U_i multiply by ρ(g_i). On one factor put s²=1−q_i² and ||x||=1. The squared-norm loss of D_i U_i D_i equals 3/4(||Q_i x||²+||Q_i U_i D_i x||²). If ||Q_i x||≥s/4 it is ≥3s²/64. Otherwise ||Q_i U_i P_i x||≥s||P_i x|| and the Q_i contribution after the first damping is ≤||Q_i x||/2; thus ||Q_i U_i D_i x||≥s(sqrt(15/16)−1/8)>s/2 for s>0. Therefore ||D_i U_i D_i||≤sqrt(1−3s²/64)≤exp(−3s²/128). When i≠j, D_i commutes with U_j, even though U_i and U_j need not commute. For D=∏D_i, D(∏U_i)D is the ordered product of the sandwiched operators. For h₀=H_k h, ||D^−1(h₀v)||≤2^k||h₀||||v||; take an arbitrary pair of unit vectors v,w and bound the matrix element with the two damped inverse vectors. The h₀h₁ and h₁h₀ terms total at most 2sqrt(τ_k) and h₁² costs τ_k since multiplication is unitary. This proves the claim.

The tail is directly controlled by original mixed conditional Hellinger influences: for each positive integer r,
\[
 \tau_k\binom{k+1}{r}\le
 \sum_{|T|=r}\Big\|\prod_{i\in T}Q_i\,h\Big\|_2^2
 =2^{-r}\sum_{|T|=r}\mathbb E\big|\textstyle\sum_{S\subseteq T}(-1)^{|S|}h(g^{(S)})\big|^2
\]
for k+1≥r. Here g^{(S)} replaces exactly S by independent draws, shared across corners. The equality is obtained by successive conditional replacements (each independent coordinate gives factor 2). The inequality counts the number of r-subsets of each centered ANOVA support. In particular, on a column where A≳n/β, total first influence o(n/β) suffices: choose k a small fixed fraction of A to get exponentially small low-degree Fourier component and o(1) tail. This removes a binomial factor from a direct sum over supports. If an application uses a receiver law with B=β log β, use A≳n/B instead. For a required O(β^−2) Fourier error, the displayed inequality alone requires τ_k=O(β^−4), not merely o(1). This is a bound on an individual operator Fourier coefficient; summing it to claim a density/supnorm or total-variation bound is not justified. Treat the separate unmarked and marked h's under their original normalizers.
