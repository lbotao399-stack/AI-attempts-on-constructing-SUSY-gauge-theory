# Energy-adapted observation from exact native end (no Gram division)
Signed 947_breaking_scope, Dec27. New deterministic construction + response derivative HS estimate conditional spectral local density. No full source variance yet.

At scale h suppose native/partial mixed Poincare and sharp augmented inverse T=D+B with R=T^-1 op≤Ch, L=R S† A0^-1 norm≤C√h, A0=I−SS†, ||S||≤Ch^-1/2; exact I=L S+R D. Construct NEW observation S_e=h^-1 L† (split input chirality and J partner rows if needed). Crucially no inverse Gram, no spectral projector:
||v||² ≤|〈L†v,Sv〉|+|〈v,R Dv〉|≤C h^-1/2||L†v||||v||+Ch||Dv||||v||,
hence ||v||²≤C h||S_e v||²+C h²||Dv||². Also ||S_e||≤Ch^-1/2 and
D L = S† A0^-1−B L, norm≤C h^-1/2,
so ||D S_e†||≤C h^-3/2 EXACTLY. Split chirality retains energy bound since H=D†D commutes Γ. Gauge covariance/locality inherited from L, no division on rare singular fields (T bounded inverse even partial retained defects). This avoids demanding raw transported fourbox observation has small Dirac energy (typically fails UV gauge fluctuations).

Let A_e=D†D+h^-1 S_e†S_e, G=A_e^-1, L_H=h^-1 G S_e†. Positive lower≥c h^-2; G≤C(H+h^-2)^-1 operator order. Locality scale h by cosh quadratic conjugation as prior note (uniform weighted second moment required). On compatible local spectral-density history assume site diag low dyadic shell P_Y (|D|∼Y/h up to 1) ≤C min(1,Y²/h²), as earlier conditional 947scope bound (not unconditional). Then diagonal G(x,x)≤C(1+log h) by spectral sum; ||G e_x||²≤||G||G_xx≤C h² log h. Energy ||D†G e_x||=||D G e_x||≤sqrt(G_xx)≤C sqrt(log h), using D normal, H≤A_e.
Since D† commutes H, [D†,A_e]=h^-1[D†,S_e†S_e], norm≤C h^-3 (D† S_e† same energy by normality, S_e D† adjoint). Therefore
G D† = D† G + G[D†,A_e]G,
and ||G D† e_x||≤C sqrt(log h)+Ch² h^-3 h sqrt(log h)≤C sqrt(log h).
This supplies both local Green column bounds with only weak site-density exponent2, not sharp4, using actual energy-adapted response. For exponentially local vectors near site, weighted l1 envelopes yield corresponding bound. No full Gram inverse.

For response column φ=L_H e_root, ||φ||≤C√h, ||Dφ||≤C h^-1/2: from A_e φ=h^-1 S_e† e, energy≤h^-1||S_eφ||≤C/h. Fine link derivative δ_i D exp-local near i (normalized unit tangent), hold S_e fixed FIRST. δφ=−G(δD† D+D†δD)φ. With local column estimates and finite exp-local δD_i support,
Σ_i||G D† δD_i φ||²≤C log h ||φ||²≤C h log h,
Σ_i||G δD_i† Dφ||²≤C h² log h ||Dφ||²≤C h log h.
Hence summed response derivative HS at fixed observation ≤C h log h. Actual Gaussian unit direction adds explicit weak g² and local covariance factors. This is desired scale for variance of source pullback against local curvature noise (prior naive derivative O(h³) removed). Also zeroth noise covariance gives O(||φ||²)=O(h). Caution: source Steins need grouped divergence/score, not only HS; derivatives of S_e=A dependent on D and native S, and gauge covariance/normalizer/occupied scalar terms remain. Deriving δS_e via L=T^-1 S† A0^-1 gives direct local inverse terms, perhaps similar Green/energy estimates, but not included here. Growing h supplier and local spectral density still conditional on actual compatible graph; this is exact construction within those hypotheses, not proof of physical rarity. No grade.
