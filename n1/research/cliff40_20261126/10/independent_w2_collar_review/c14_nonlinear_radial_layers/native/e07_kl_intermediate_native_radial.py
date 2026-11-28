from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json, sys
assert len(sys.argv)==3
a,b=map(Q,sys.argv[1:])
ka,kb=a,b
assert Q('.02')<=a<b<=Q('.08')
source='e07_shell_k_hessian_closure.py'
s=Path(source).read_text()
s=s.replace("exec(prep[:prep.index('def sq(')])", """exec(prep[:prep.index('def sq(')].replace("'.005','.02','.002'",r"'" + str(a) + "','" + str(b) + "','.002'").replace("N=12","N=20").replace("m2['k']<F('.000245')","m2['k']<F('.0065')"))""")
s=s.replace("assert Rhi<0", "assert Dtot>0")
s=s.replace('pshift=pW+pL; pf=1/(1-pshift)', "pshift=pW+pL; pf=1/(1-pshift); assert (1-F('2e-7'))*(1-pshift)*(1-2*cmax*aw['k'])**4>F('.95')")
s=s.replace("old .005-.020 annulus strictly", "new annulus interval (check upper sign)")
s=s.replace("'e07_shell_k_hessian_closure.json'", "('e07_kl_intermediate_native_radial_'+str(ka.numerator)+'_'+str(ka.denominator)+'_'+str(kb.numerator)+'_'+str(kb.denominator)+'.json')")
s=s.replace("dict(raw_signed_all_six_at_fixed_w=", "dict(k_chord=[str(ka),str(kb)],l_chord=str(l),geometric_k_l_w_lower=str(m['k'][0]*m['l'][0]*wlo),root_D_lower=str(F('.95')*sum(F(json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())['raw_common'])*(F(json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())['P'])-F('5e-8')) for i in range(6))),source_digest=sha256(Path(source).read_bytes()).hexdigest(),raw_signed_all_six_at_fixed_w=")
exec(s)
