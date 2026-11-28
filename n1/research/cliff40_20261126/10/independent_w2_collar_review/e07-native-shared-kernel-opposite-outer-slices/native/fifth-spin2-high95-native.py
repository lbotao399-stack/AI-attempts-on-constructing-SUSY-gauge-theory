"""Predeclared second physical conditional: change q radius and relative q-s orientation, same w disk rule."""
from pathlib import Path
from hashlib import sha256
p=Path('fifth-spin2-conditional-w-native.py')
assert sha256(p.read_bytes()).hexdigest()=='ce0691da71a6cf2fff4098a5b24c10b0a0d9b01d0d799b703dbf7c561729e161'
s=p.read_text().replace("'3/5','4/5','0','0'","'4/5','3/5','0','0'").replace("'12/25','16/25','9/25','-12/25'","'2436/3205','1827/3205','-160/641','120/641'").replace('b*iv.cos(phi),-vy,b*iv.sin(phi)','b*iv.cos(phi),vy,b*iv.sin(phi)')
# The original word assertion remains unchanged because unit direction b_perp flips with w_y.
s=s.replace("exec(compile(s,str(p),'exec'),globals())", """s=s.replace('fifth-spin2-conditional-w-positive-receiver.json','fifth-spin2-high95-positive-receiver.json').replace('45273c66e6fc578a2740b36cacc3df9634bfb0338a375c01ba6d1d18cad5af04','fa905ae179070bb523e6ba9470de993a8f8f4041a4a8bc5df76128fe113fc1a9').replace('F(4,5))*ws-ivf(F(3,5))*vy','F(609,641))*ws-ivf(F(200,641))*vy')
exec(compile(s,str(p),'exec'),globals())""")
exec(compile(s,str(p),'exec'),globals())
