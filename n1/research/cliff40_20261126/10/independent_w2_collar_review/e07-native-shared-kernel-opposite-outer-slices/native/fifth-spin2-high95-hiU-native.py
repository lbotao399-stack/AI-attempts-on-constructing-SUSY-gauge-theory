"""Predeclared second physical conditional: change q radius and relative q-s orientation, same w disk rule."""
from pathlib import Path
from hashlib import sha256
p=Path('fifth-spin2-conditional-w-native.py')
assert sha256(p.read_bytes()).hexdigest()=='ce0691da71a6cf2fff4098a5b24c10b0a0d9b01d0d799b703dbf7c561729e161'
s=p.read_text().replace("'3/5','4/5','0','0'","'4/5','3/5','0','0'").replace("'12/25','16/25','9/25','-12/25'","'171418254105900604/225531833478024245','128563690579425453/225531833478024245','-11259007457034240/45106366695604849','8444255592775680/45106366695604849'").replace('b*iv.cos(phi),-vy,b*iv.sin(phi)','b*iv.cos(phi),vy,b*iv.sin(phi)')
# The original word assertion remains unchanged because unit direction b_perp flips with w_y.
s=s.replace("exec(compile(s,str(p),'exec'),globals())", """s=s.replace('fifth-spin2-conditional-w-positive-receiver.json','fifth-spin2-high95-hiU-receiver.json').replace('45273c66e6fc578a2740b36cacc3df9634bfb0338a375c01ba6d1d18cad5af04','7116b79f231ebb0f05d21b1782829a9a3a298022c1137faaacfd2fb4c73052e4').replace('F(4,5))*ws-ivf(F(3,5))*vy','F(42854563526475151,45106366695604849))*ws-ivf(F(14073759321292800,45106366695604849))*vy')
exec(compile(s,str(p),'exec'),globals())""")
exec(compile(s,str(p),'exec'),globals())
